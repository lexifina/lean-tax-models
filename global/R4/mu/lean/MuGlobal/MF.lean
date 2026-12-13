import MuGlobal.Model
import MuGlobal.Y2026.Model
import MuGlobal.Periods
import MuGlobal.Cover
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# MU: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

* Company `dividendsReceived`: Mauritius: dividends paid by a resident company are exempt income (ITA 1995 Second Schedule Part I item 1).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace MuGlobal.MF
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

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  []

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) ((if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

def dropDivs (g : CanonGlobal) (ex : Int) : CanonGlobal :=
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        let ex := if g.entity == .company then exemptDivs m g else 0
        if ex ≤ 0 then f.run a g p else f.run a (dropDivs g ex) p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, rent) are the household's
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

/-- Dividends of non-resident companies (ITA ss. 5 (1) (b), 5 (3) (a), 10 (1) (d)): `incomes[]` dividend records with
`foreign` = true, and the household `dividends` when `incomePayers.dividends.payerResident` is false. -/
def foreignDividends (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.entity == .company then c else
  let recs := isum ((g.incomes.filter (fun r => r.kind == .dividend && r.foreign)).map (·.amount))
  let payer := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
    | .ok p => (match p.getObjVal? TaxKernel.K.«dividends».name with | .ok d => d | _ => Json.null)
    | _ => (match c.raw.getObjVal? TaxKernel.K.«incomePayers».name with
            | .ok p => (match p.getObjVal? TaxKernel.K.«dividends».name with | .ok d => d | _ => Json.null)
            | _ => Json.null)
  let allF := (match payer.getObjVal? TaxKernel.K.«payerResident».name with | .ok (.bool false) => true | _ => false) && decide (c.dividends > 0)
  let fd := recs + (if allF then c.dividends else 0)
  if fd ≤ 0 then c else
  { c with raw := (c.raw.setObjVal! TaxKernel.K.«muForeignDividends».name (toJson fd)).setObjVal! TaxKernel.K.«muDividendsAllForeign».name (Json.bool allF) }

/-- ITA 1995 Second Schedule Part II Sub-Part B item 3 (c) (MRA consolidation of 19 October 2026): exempt, interest
payable on « a savings or fixed deposit account held by an individual, a société or a succession with any bank or a
non-bank deposit taking institution under the Banking Act ». The payer is stated on the line: an `incomes[]` interest
record with `payer` = "bank" (or `payerClass` = "bankDeposit"), or for the household `interest` aggregate
`incomePayers.interest.payer` = "bank" or `household.interestPayer` = "bankDeposit". Unstated: taxable, as before. -/
def depositInterestExempt (g : CanonGlobal) (c0 c : HouseholdLine) : HouseholdLine :=
  if g.entity == .company then c else
  let raws := (TaxKernel.K.«incomes».arr g.raw).toList
  let isBank (j : Json) : Bool := TaxKernel.K.«payer».str j == "bank" || TaxKernel.K.«payerClass».str j == "bankDeposit"
  let recs := isum (g.incomes.zipIdx.filterMap fun (r, i) =>
    if r.kind == .interest && !r.foreign && r.amount > 0 && isBank (raws.getD i Json.null) then some r.amount else none)
  let payer := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
    | .ok p => (match p.getObjVal? TaxKernel.K.«interest».name with | .ok d => d | _ => Json.null)
    | _ => (match c0.raw.getObjVal? TaxKernel.K.«incomePayers».name with
            | .ok p => (match p.getObjVal? TaxKernel.K.«interest».name with | .ok d => d | _ => Json.null)
            | _ => Json.null)
  let aggBank := isBank payer || TaxKernel.K.«interestPayer».str c0.raw == "bankDeposit" || TaxKernel.K.«interestPayer».str g.raw == "bankDeposit"
  let ex := recs + (if aggBank then pos c0.interest else 0)
  if ex ≤ 0 then c else
  { c with interest := c.interest - ex,
           raw := (c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest - ex))).setObjVal! TaxKernel.K.«muExemptDepositInterest».name (toJson ex) }

def withMF0 (m : GlobalModel) : GlobalModel := { m with route := fun g => foreignDividends g (depositInterestExempt g (m.route g) (foldRecords [.interest, .rent] g (m.route g))), families := m.families.map (wrapCit m) ++ [family m] }

/-- The self-employed social contribution (SCSBA 2021 s. 4 (1) (d)-(f), in force since 2021) on the 2025 key as well:
the 2026 key carries it as its own family. -/
def csgSelf25 (m : GlobalModel) : Family :=
  { name := "2300 Social contribution of the self-employed (SCSBA 2021 s. 4 (1) (d)-(f)), 2025", covers := [],
    run := fun args g _ => if m.year == 0 then MuGlobal.Y2026.csgSelf26.run args g [] else [] }

def withMF (m : GlobalModel) : GlobalModel :=
  let x := withMF0 m
  { x with families := x.families ++ [csgSelf25 m] }

-- base: MuGlobal.Cover.dated
def before : DatedModel := MuGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end MuGlobal.MF
