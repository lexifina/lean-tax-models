import CnhkGlobal.Model
import CnhkGlobal.Y2026.Model
import CnhkGlobal.Y2026.Model
import CnhkGlobal.Periods
import CnhkGlobal.Cover
import CnhkGlobal.CxeConcepts
import CnhkGlobal.PersonalAssessment
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CN-HK: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Hong Kong, Inland Revenue Ordinance (Cap. 112).

* Household `rentalIncome`: property tax at the standard rate of 15 % on the net assessable value, the rent less the 20 % statutory allowance for repairs and outgoings (s. 5 (1), 5B (2)).
* Adults' `selfEmployment`: profits tax of an unincorporated business (s. 14), two-tiered: 7.5 % on the first HKD 2,000,000 of assessable profits and 15 % on the rest (s. 14 (2) (b), Schedule 8A s. 2), per person, after the mandatory MPF contributions of a self-employed person (s. 16AA, Schedule 3B) and less the year's reduction (s. 100 (2), Schedule 43).
* Personal assessment (Part 7): `PersonalAssessment.lean`, one more charge when the election lowers the household's tax.
* Company `dividendsReceived`: s. 26 (a): dividends from a corporation chargeable to profits tax are not included in assessable profits.
* Interest and dividends of individuals stay untaxed (no tax on them in Hong Kong).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace CnhkGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let c := m.route g
  let c0 := prev.foldl (fun c (i, d) => addWages c i d) c
  jsonIncomeTax (m.pit args (adds.foldl (fun c (i, d) => addWages c i d) c0)) - jsonIncomeTax (m.pit args c0)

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
  let p := PersonalAssessment.yearParams m.year
  (if 0 < h.rentalIncome then
    [charge .pit "Property tax" h.rentalIncome PersonalAssessment.netAssessableValue PersonalAssessment.propertyTax
      (eventTag := some .householdRent)
      (statute := "IRO s. 5 (1), (1A) (b) (ii), 5B (2) (15 % of the rent less 20 %)")] else [])
  ++ ((seOf g).filterMap fun (i, x) => if 0 < x then
    some (PersonalAssessment.profitsCharge p x (PersonalAssessment.selfEmployedMpf p h i) s!"adult {i + 1}") else none)
  ++ PersonalAssessment.charges p h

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

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families.map (wrapCit m) ++ [family m] }

-- base: CnhkGlobal.Cover.dated
def before : DatedModel := CnhkGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

-- O3C literal pins: begin
-- provenance: statute (IRO s. 5 (1), 5B (2): property tax 15 % of rent less 20 % repairs allowance; s. 14 (2) (b), Sch. 8A s. 2: 7.5 % on first 2,000,000, 15 % above; ss. 16AA, 100 (2), Sch. 3B, 43)
-- rent 100,003: net 80 % = 80,002.4 -> 80,002; 15 % = 12,000.3 -> 12,000
-- self-employment 2,018,100, aged 40: less MPF 18,000 = 2,000,100: 2,000,000 * 7.5 % = 150,000 + 100 * 15 % = 15 -> 150,015,
-- less 3,000 (s. 100 (2), Sch. 43 for 2025/26) -> 147,015
-- self-employment 2,010,000, aged 65 (no MPF): 150,000 + 10,000 * 15 % = 1,500 -> 151,500, less 3,000 -> 148,500
#guard (charges CnhkGlobal.model [] (CanonGlobal.ofCanon { id := "a", adults := [{ age := 40, selfEmployment := 2018100 }], rentalIncome := 100003 })).map (·.due) == [12000, 147015]
#guard (charges CnhkGlobal.model [] (CanonGlobal.ofCanon { id := "a", adults := [{ age := 65, selfEmployment := 2010000 }] })).map (·.due) == [148500]
-- provenance: statute (IRO s. 26 (a): a dividend from a corporation chargeable to profits tax is not included: 100 % exempt)
#guard exemptDivs CnhkGlobal.model { id := "c", entity := .company, household := { id := "c" }, company := { dividendsReceived := 500003 } } == 500003
-- O3C literal pins: end

end CnhkGlobal.MF
