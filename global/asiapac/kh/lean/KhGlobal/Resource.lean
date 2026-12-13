import KhGlobal.Corporate
import TaxKernel.Global2
import TaxKernel.Keys
import KhGlobal.FamilyIds

/-!
# Cambodia: petroleum and mineral operation income, 2025 and 2026

National scope. Prakas 174 and 175, 20 March 2024, arts 2–5, 10–11, 16;
Law on Taxation 2023 art 127. Official versions, URL, hashes and conditions:
owners/KH/RESOURCE_CIT_LAW.md and RESOURCE_INPUTS.md.

Art 4: «អត្រា ៣០ (សាមសិប) ភាគរយ» (30%); additional bands:
«ដល់ ១,៣ | ០%», «លើសពី ១,៣ ដល់ ១,៦ | ១០%»,
«លើសពី ១,៦ ដល់ ២ | ២០%», «លើសពី ២ ឡើងទៅ | ៣០%».
Art 5: «បំណុល ៣ (បី) ធៀបនឹង ដើមទុន ១ (មួយ)» (debt/equity 3:1).
These fixed provisions apply to both owned years. No annual indexation.

Each calculation represents one agreement/licence area, with that area's profit
and statutory add-backs/exempt income, excluding other activities. Depreciation
and closure adjustments are supplied in those accounts, not computed here.
Positive carried losses cannot be assessed without their area and year history.
The art 4 published examples use a ratio rounded to two decimal places and
whole-unit intermediate amounts. Exact half ties have no sourced tie rule here
and are returned as unsupported, rather than assigned a rounding direction.
-/

namespace KhGlobal.Resource
open TaxKernel TaxKernel.Global Lean

def companyJson (g : CanonGlobal) : Json :=
  (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null

def number? (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok (.num n) => some (numToInt n)
  | _ => none

def selected (g : CanonGlobal) : Bool :=
  g.entity == .company &&
    (g.company.flags.any (fun f => ["petroleumOperations", "mineralOperations",
      "forestryOperations"].contains f) ||
     (number? (companyJson g) "resourceCumulativeIncome").getD 0 != 0 ||
     (number? (companyJson g) "resourceCumulativeExpenditure").getD 0 != 0)

def nearest (what : String) (n d : Int) : Except String Int :=
  if d ≤ 0 then .error (what ++ ": positive denominator required")
  else if 2 * (n % d) == d then
    .error (what ++ ": exact half tie; the official examples do not specify a tie rule")
  else .ok (divR .halfUp n d)

def required (j : Json) (key : String) : Except String Int :=
  match number? j key with
  | some n => .ok n
  | none => .error ("missing numeric company." ++ key)

def bandTax (profit ratio lower upper rate : Int) : Except String Int := do
  let top := if upper == 0 then ratio else min ratio upper
  if top ≤ lower then return 0
  let base ← nearest "excess-income band base" (profit * (top - lower)) top
  nearest "excess-income band tax" (base * rate) 100

/-- Returns annual liability before payments on account, for one assessment area. -/
def charges (g : CanonGlobal) : Except String (List Charge) := do
  let co := g.company
  let j := companyJson g
  let petroleum := co.flags.contains "petroleumOperations"
  let mineral := co.flags.contains "mineralOperations"
  if petroleum == mineral || co.flags.contains "forestryOperations" then
    throw "exactly one petroleum agreement or mineral licence classification is required; other resource classes are not computed"
  let areas ← if (j.getObjVal? TaxKernel.K.«resourceAreaCount».name).isOk then
    required j "resourceAreaCount" else pure 1
  let otherIncome ← if (j.getObjVal? TaxKernel.K.«resourceOtherIncome».name).isOk then
    required j "resourceOtherIncome" else pure 0
  if areas != 1 || otherIncome != 0 then
    throw "mixed areas or other activities: separate area accounts are required by articles 10–11"
  if co.lossesForward != 0 then
    throw "carried losses: area and year history under article 11 is not modelled"
  if co.interestExpense < 0 || co.debt < 0 || co.equity < 0 then
    throw "negative interest, debt or equity is outside the implemented article 5 calculation"
  if co.interestExpense > 0 &&
      (co.debt ≤ 0 || (number? j "debt").isNone || (number? j "equity").isNone) then
    throw "interest deduction requires positive debt and an explicit equity amount under article 5"
  let income ← required j "resourceCumulativeIncome"
  let expenditure ← required j "resourceCumulativeExpenditure"
  if income < 0 || expenditure ≤ 0 then
    throw "cumulative income must be nonnegative and cumulative expenditure positive"
  let ratio ← nearest "cumulative ratio at two decimal places" (income * 100) expenditure
  let interestNumerator := co.interestExpense * min co.debt (3 * co.equity)
  let allowedInterest ← if co.interestExpense == 0 then pure 0 else
    if interestNumerator % co.debt != 0 then
      throw "fractional permitted interest: article 5 rounding precision is not established"
    else pure (interestNumerator / co.debt)
  let base := co.profit + co.addBacks - co.exemptIncome + co.interestExpense - allowedInterest
  let profit := pos base
  let ordinary ← nearest "resource income tax" (profit * 30) 100
  let b1 ← bandTax profit ratio 130 160 10
  let b2 ← bandTax profit ratio 160 200 20
  let b3 ← bandTax profit ratio 200 0 30
  let instrument := if petroleum then "Prakas 174/2024" else "Prakas 175/2024"
  let st := instrument ++ " arts 2–5,10–11,16; Law on Taxation 2023 art 127; one agreement/licence area, no carried losses; art 4 example rounding (two-decimal ratio, whole-unit amounts)"
  return [charge .cit "Tax on income (resource operations)" base (fun _ => profit)
      (fun _ => ordinary) (statute := st),
    charge .cit "Additional tax on excess income (resource operations)" profit id
      (fun _ => b1 + b2 + b3) (statute := st)]

def oldScope : String :=
  "minimum tax (1 % of turnover), small-taxpayer bands and the 30 % resource rate not modelled"

/-- Applied after the year plans so diagnostics survive the 2026 plan. -/
def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.id != some KhGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then f else
      { f with run := fun args g prev =>
        let prior := f.run args g prev
        if !selected g then prior else
        let others := prior.filter fun c => c.tax != Corporate.cit.name
        match charges g with
        | .ok cs => cs ++ others
        | .error _ => others },
    unsupported := fun args g =>
      let prior := m.unsupported args g
      if !selected g then prior else
      let rest := prior.filter (· != oldScope)
      match charges g with
      | .ok _ => rest
      | .error reason => rest ++ ["resource company income tax not computed: " ++ reason] }

def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end KhGlobal.Resource
