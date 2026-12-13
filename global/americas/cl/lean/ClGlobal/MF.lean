import ClGlobal.Model
import ClGlobal.Y2026.Model
import ClGlobal.CxeConcepts
import ClGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CL: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

* Company `disposals`: Chile: a company's gains on the sale of assets are part of its first-category net income (LIR art. 14, 20 N° 5; the art. 17 N° 8 single-tax regimes are for individuals), with the cost readjusted by the CPI (art. 41: `indexBp`); a net loss is not set off here.
* Company `dividendsReceived`: LIR art. 33 N° 2 a): dividends a first-category taxpayer receives from other companies subject to first-category tax are deducted from its net taxable income.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace ClGlobal.MF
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
  let d := pos h.dividends
  if d == 0 then [] else
  let payer := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«dividends».name
  -- The allocated credit is a fact from the issuer's account, not inferred from its current rate.
  let cr := if payerOf g "dividends" == "company" && TaxKernel.K.«payerResident».bool payer then
              pos (TaxKernel.K.«corporateTaxCredit».int payer 0) else 0
  let restitution := decide (cr > 0) && TaxKernel.K.«creditSubjectToRestitution».bool payer
  let c := m.route g
  let exemptRent := min (pos c.rentalIncome) (ClGlobal.Cover.dfl2ExemptRent g) -- DFL N° 2 art. 15; Ley 21.420 art. 4
  let rent := c.rentalIncome - exemptRent
  let c := if exemptRent == 0 then c else
    { c with rentalIncome := rent, raw := c.raw.setObjVal! TaxKernel.K.«rentalIncome».name (toJson rent) }
  -- Add ordinary taxable income through the net-income input: no wage or professional-expense deduction.
  let c' : HouseholdLine :=
    { c with
      rentalIncome := c.rentalIncome + d + cr
      raw := c.raw.setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + d + cr)) }
  let tax := jsonIncomeTax (m.pit args c') - jsonIncomeTax (m.pit args c)
  let debit := if restitution then pct 3500 cr else 0
  let unit := if TaxKernel.K.«year».int g.raw 2025 >= 2026 then ClTax26.utaDec else ClTax.utaDec
  let ds := split g d
  let cs := split g cr
  let special := if restitution then
    isum ((ds.zip cs).map fun (a, b) => pct 500 (pos (a.2 + b.2 - 310 * unit))) else 0
  -- Non-refundable relief first; the separately allocated first-category credit can be refunded (Art.56).
  let usedSpecial := min (pos special) (pos (tax + debit))
  [charge .pit "Impuesto global complementario (dividendos)" d (fun _ => d + cr)
     (fun _ => tax + debit) (credit := cr + usedSpecial) (refundable := true)
     (event := "household dividends")
     (statute := "LIR arts.52,54 N1,56 N3-N4: taxable dividends; allocated first-category credit gross-up; 35% debit only for credit subject to restitution; 5% relief on qualifying gross dividends above310UTA")]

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
  (if true then pct 10000 (pos (isum (g.disposals.map fun d => d.proceeds - divR .down (d.cost * d.indexBp) BP - d.costs))) else 0)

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

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g => foldRecords [.interest, .rent] g (m.route g)
    families := m.families.map (wrapCit m) ++ [family m]
    unsupported := fun args g => m.unsupported args g ++
      (if !g.companyOnly && g.household.dividends > 0 &&
          intField ((g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«dividends».name) "corporateTaxCredit" 0 == 0 then
         ["Dividend income is assessed without an allocated first-category credit; provide incomePayers.dividends.corporateTaxCredit and creditSubjectToRestitution from the issuer's account when applicable"] else []) }

-- base: ClGlobal.dated
def before : DatedModel := ClGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end ClGlobal.MF
