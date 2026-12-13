import LuTax.Params
import TaxKernel.Keys

/-!
Monthly ordinary cash wage credit, national Luxembourg, tax years 2025 and 2026 only.
LIR 139quater(1)-(4), official coordinated 2025/2026; RGD 26 April 2019 A279 art. 1(2)-(3),
as amended by RGD 17 December 2021 A911 and 23 December 2022 A659. Sources/conditions:
owners/LU/CISSM_MONTHLY_SOURCE_REVIEW.json, official ACD examples updated 11 February 2025.
«de 1 800 euros à 3 000 euros ... 81 euros par mois»;
«81 / 600 x [3 600 – salaire brut mensuel (fictif)]»; «arrondi au cent ... supérieur».
Both years retain these fixed figures. Actual paid/full-time hours are inputs.
Only complete twelve-month, positively paid cash-wage records are priced here; explicit zero
bonus, overtime and benefits-in-kind facts keep their separate rules outside this branch.
Other annual income-tax and contribution calculations keep their existing input assumptions.
-/
namespace LuTax.MonthlyWageCredit
open TaxKernel Lean

private def upC (n d : Int) : Int := if n ≤ 0 || d ≤ 0 then 0 else (n + d - 1) / d

/-- LIR 139quater(3), RGD 2019 art. 1(2)-(3): fictive monthly gross, theoretical credit, hours fraction.
The theoretical and paid credits round upwards to cents, as in the official worked steps. -/
def cashCreditC (grossC paidH fullH : Int) : Int :=
  if grossC ≤ 0 || paidH ≤ 0 || fullH < paidH then 0 else
  let scaled := grossC * fullH
  if scaled < 180000 * paidH || 360000 * paidH ≤ scaled then 0 else
  let theoretical := if scaled ≤ 300000 * paidH then 8100
    else upC (81 * (360000 * paidH - scaled)) (600 * paidH)
  upC (theoretical * paidH) fullH

def rawAdults (c : HouseholdLine) : Array Json :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with | .ok (.arr a) => a | _ => #[]

private def month? (j : Json) (i : Nat) : Option (Int × Int) := do
  let m ← (j.getObjValAs? Int "month").toOption
  let g ← (j.getObjValAs? Int "grossCents").toOption
  let h ← (j.getObjValAs? Int "paidHoursHundredths").toOption
  let f ← (j.getObjValAs? Int "fullTimeHoursHundredths").toOption
  let bonus ← (j.getObjValAs? Int "nonPeriodicCents").toOption
  let overtimePay ← (j.getObjValAs? Int "overtimePayCents").toOption
  let overtimeH ← (j.getObjValAs? Int "overtimeHoursHundredths").toOption
  let benefit ← (j.getObjValAs? Int "benefitInKindCents").toOption
  if m == (i : Int) + 1 && 0 < g && 0 < h && h ≤ f &&
      bonus == 0 && overtimePay == 0 && overtimeH == 0 && benefit == 0 then
    some (g, cashCreditC g h f)
  else none

/-- Eligibility is explicit for the full input year. Missing or incomplete facts do not activate this branch. -/
def annualCredit? (c : HouseholdLine) (i : Nat) : Option Int :=
  if !(c.year == 2025 || c.year == 2026) then none else do
  let a := c.adults.getD i default
  let j := (rawAdults c).getD i Json.null
  let taxingRight ← (j.getObjValAs? Bool "luxembourgSalaryTaxingRight").toOption
  let insured ← (j.getObjValAs? Bool "wageCompulsoryInsuranceCovered").toOption
  let card ← (j.getObjValAs? Bool "salaryWithholdingCard").toOption
  let single ← (j.getObjValAs? Bool "singleSalaryEmployment").toOption
  let ms ← match j.getObjVal? TaxKernel.K.«monthlyWages».name with | .ok (.arr xs) => some xs | _ => none
  if !(taxingRight && insured && card && single && ms.size == 12 && a.selfEmployment == 0 && a.pension == 0) then none else do
  let fs ← (ms.toList.zipIdx).mapM (fun (m, k) => month? m k)
  let totalC := fs.foldl (fun n f => n + f.1) 0
  if totalC / 100 != a.wages then none else some (fs.foldl (fun n f => n + f.2) 0)

private def supplied (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«monthlyWages».name with | .ok (.arr a) => !a.isEmpty | _ => false

def notes (c : HouseholdLine) : List String :=
  (c.adults.zipIdx).flatMap fun (_, i) =>
    if !(supplied ((rawAdults c).getD i Json.null)) then [] else
    if (annualCredit? c i).isSome then
      ["CISSM uses supplied monthly ordinary cash wages and actual/full-time hours with explicit taxing-right, compulsory-insurance and tax-card and single-employment facts. Other income-tax and contribution components retain the existing annual income approximation."]
    else
      ["CISSM monthly calculation not computed: this branch requires all 12 positively paid months in 2025/2026, matching annual wages, explicit taxing-right/insurance/tax-card and single-employment facts and zero bonus/overtime/benefits in kind; mixed income is outside its scope. The existing annual wage estimate is retained."]

end LuTax.MonthlyWageCredit
