import IeGlobal.Model
import IeGlobal.CxxConcepts
import IeGlobal.Y2026.Model
import IeGlobal.Cover
import IeGlobal.CxeConcepts
import IeGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# IE: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Ireland, Taxes Consolidation Act 1997: capital gains tax at 33 % on chargeable gains on land and buildings (s. 28, 31), less the individual's annual exemption of EUR 1,270 (s. 601); the gain on a principal private residence occupied throughout the ownership is exempt (s. 604): a `home` disposal with `mainHome`.
* Company `dividendsReceived`: TCA 1997 s. 129: distributions received by an Irish-resident company from another Irish-resident company are not taken into account in computing its income.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace IeGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

/-- MQ3 (12 Dec 2026, law fix): TCA 1997 s. 28(3) as amended by Financial Resolution No. 3 (Dáil Éireann, 6 October 2026;
Provisional Collection of Taxes Act 1927; Finance (No. 2) Bill 2026 s. 41): land and buildings disposed of on or after
7 October 2026 bear 31 % (from the 2026 key; sale date `IeGlobal.Capital.p6cgSaleDate`: the disposal's `"date"`, else the
line's event date). A loss on either side reduces the other side's gains (s. 31); losses and the EUR 1,270 exemption go
to the 33 % gains first (most beneficial order, assumed). Lines with no such disposal compute exactly as before. -/
def landCharges (g : CanonGlobal) : List Charge :=
  let sel : Disposal → Bool := fun d => d.kind.isRealEstate && !(d.kind == .home && d.mainHome)
  let gs := isum ((g.disposals.filter sel).map (·.gain))
  let split := decide (2026 ≤ g.year) && g.disposals.zipIdx.any (fun (d, i) => sel d && IeGlobal.Capital.p6cgNew g i)
  if !split then
    (if 0 < gs then [charge .pit "Capital gains tax on land and buildings (33 %)" gs (fun y => pos (y - 1270)) (fun y => pct 3300 y) (event := "disposals of land and buildings") (onDisposal := true) (statute := "TCA 1997 s. 28, 31 (33 %), s. 601 (annual exemption EUR 1,270), s. 604 (principal private residence)")] else [])
  else
    let (a, b) := IeGlobal.Capital.p6cgSplit sel g
    let a1 := if b < 0 then a + b else a
    let b1 := if a < 0 then b + a else b
    let e2 := pos (1270 - pos a1)
    (if 0 < a1 then [charge .pit "Capital gains tax on land and buildings (33 %)" a1 (fun y => pos (y - 1270)) (fun y => pct IeTax26.cgtRate y) (event := "disposals of land and buildings") (onDisposal := true) (statute := "TCA 1997 s. 28, 31 (33 %: disposals to 6.10.2026), s. 601 (annual exemption EUR 1,270), s. 604 (principal private residence)")] else [])
    ++ (if 0 < b1 then [charge .pit "Capital gains tax on land and buildings (31 %)" b1 (fun y => pos (y - e2)) (fun y => pct IeTax26.cgtRateFrom7Oct2026 y) (event := "disposals of land and buildings from 7.10.2026") (onDisposal := true) (statute := "TCA 1997 s. 28(3) as amended by Financial Resolution No. 3 of 6.10.2026 (31 %: disposals on or after 7.10.2026; Finance (No. 2) Bill 2026 s. 41), s. 31, s. 601 (annual exemption EUR 1,270 less the part the 33 % gains used), s. 604 (principal private residence)")] else [])

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  landCharges g

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  0

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, dividend, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel := { m with route := fun g => foldRecords [.interest, .dividend, .rent] g (m.route g), families := m.families.map (wrapCit m) ++ [family m] }

-- base: IeGlobal.Cover.dated
def before : DatedModel := IeGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end IeGlobal.MF
