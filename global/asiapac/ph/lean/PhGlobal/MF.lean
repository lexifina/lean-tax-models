import PhGlobal.Model
import PhGlobal.Y2026.Model
import PhGlobal.CxeConcepts
import PhGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# PH: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

Philippines, National Internal Revenue Code of 1997 as amended (TRAIN, CREATE).

* Household `rentalIncome`: rent of an individual is income from business or property taxed at the graduated rates of sec. 24 (A) (2); with the optional standard deduction of 40 % of gross sales or receipts (sec. 34 (L)) the taxable part is 60 % of the rent, stacked on the person's compensation income.
* Company `dividendsReceived`: sec. 27 (D) (4): dividends a domestic corporation receives from another domestic corporation are not subject to tax (no holding threshold).

* Self-employed contributions (MF2): a self-employed member of the SSS pays both shares, 15 % of the monthly salary credit (declared monthly earnings, at least PHP 5,000 and at most 35,000), plus the employees' compensation contribution of PHP 10 a month (30 from a salary credit of 14,750) (RA 11199 s. 9-A, 19; SSS Circular 2024-008, from January 2025); PhilHealth: a self-earning direct contributor pays 5 % of monthly income, the income floor PHP 10,000 and ceiling 100,000 (RA 11223 s. 10; PhilHealth Advisory 2025-0002). The schedules reached their final step in 2025 and apply in 2026. For a person who also has wages, the floor and ceiling apply to the sum (the room left by the wages). Pag-IBIG savings and the income tax treatment of the contributions are not applied here.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace PhGlobal.MF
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

/-- SSS Circular 2024-008 II.A and IV: "8,250 - 8,749.99" has total "1,285.00";
the table applies from January 2025. RA 11223 §§4(f), 10: one health premium per direct contributor. -/
def selfCharges (g : CanonGlobal) : List Charge :=
  g.household.adults.zipIdx.flatMap fun (adult, index) =>
    let earnings := Social.selfEarnings g adult index
    if earnings <= 0 then [] else
    let record := ((TaxKernel.K.«adults».arr g.household.raw)[index]?).getD Json.null
    let covered := TaxKernel.K.«phSssSelfCovered».bool record (adult.age < 60)
    let wage := pos adult.wages / 12
    let monthly := earnings / 12
    let credit := if adult.wages <= 0 then Social.salaryCredit2025 monthly else
      min (pos (35000 - wage)) (max (pos (5000 - wage)) monthly)
    let event := s!"adult {index + 1}"
    let social := if !covered || credit <= 0 then [] else
      [flatCharge .sscSelf "SSS contributions of a self-employed member (15 % of the monthly salary credit) and EC"
        (12 * (pct 1500 credit + (if credit + wage >= 14750 then 30 else 10)))
        (event := event) (level := .social) (base := 12 * credit)
        (statute := "SSS Circular 2024-008 II.A, IV; RA 11199 ss. 9-A, 19; monthly salary credit and EC")]
    let healthBase := min (pos (100000 - wage)) (max (pos (10000 - wage)) monthly)
    if (g.year == 2025 && adult.wages <= 0) || TaxKernel.K.«phPhilHealthIndirect».bool g.raw || healthBase <= 0 then social else
      social ++ [flatCharge .sscSelf "PhilHealth premium of a self-earning member (5 %)" (12 * pct 500 healthBase)
        (event := event) (level := .social) (base := 12 * healthBase)
        (statute := "RA 11223 ss. 4(f), 10; PhilHealth Advisory 2025-0002")]

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if true then (let a := ((split g (h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)))).map fun (i, x) => (i, pct 6000 x)); if a.any (0 < ·.2) then [flatCharge .pit "Income tax on rental income (graduated rates, 40 % standard deduction)" (stackedFrom m args g "wages" ([]) a) (eventTag := some .householdRent) (statute := "NIRC sec. 24 (A) (2), sec. 34 (L)") (base := sumInts (a.map (·.2)))] else []) else [])
  ++ selfCharges g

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
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (rent) are the household's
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

def withMF (m : GlobalModel) : GlobalModel := { m with route := fun g => foldRecords [.rent] g (m.route g), families := m.families.map (wrapCit m) ++ [family m] }

-- base: PhGlobal.dated
def before : DatedModel := PhGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end PhGlobal.MF
