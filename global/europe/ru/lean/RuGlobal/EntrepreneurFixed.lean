import RuGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Federal fixed contributions for a fully active registered IP with nonpositive
professional income, 2025/2026. Code419(1)(2),423(1),430(1.2),(1.3),(1.4),
(3)-(5),(7)-(9),221. Official sources, Russian quotations and mandatory factual
scope: owners/RU/ENTREPRENEUR_FIXED_PROFILE.md. This family adds no PIT deduction. -/
namespace RuGlobal.EntrepreneurFixed
open TaxKernel TaxKernel.Global Lean
open RuGlobal.HouseholdConcepts

def optionalZero (a : Json) (key : String) : Bool :=
  match a.getObjVal? key with
  | .error _ => true
  | .ok _ => (a.getObjValAs? Int key).toOption == some 0

def optionalFalse (a : Json) (key : String) : Bool :=
  match a.getObjVal? key with
  | .error _ => true
  | .ok _ => (a.getObjValAs? Bool key).toOption == some false

def facts (a : Json) : Bool :=
  let f := (a.getObjVal? TaxKernel.K.«ruIpYearFacts».name).toOption.getD Json.null
  -- Code423(1): «календарный год»; both supported calendar years have365days.
  (f.getObjValAs? Nat "registeredDays").toOption == some 365 &&
  (f.getObjValAs? Nat "activeDays").toOption == some 365 &&
  (f.getObjValAs? String "taxRegistrationRegion").toOption == some "77" &&
  (f.getObjValAs? String "taxRegime").toOption == some "generalPIT" &&
  (f.getObjValAs? Bool "receivesPension4468").toOption == some false &&
  (f.getObjValAs? Bool "otherProfessionalActivities").toOption == some false &&
  ((f.getObjValAs? Int "contributionIncome").toOption.any (fun x => x <= 0)) &&
  optionalFalse a "simplifiedRegime" &&
  ["businessRevenue", "businessCosts", "ruNpdBusinessReceipts", "ruNpdDeductionRemaining"].all
    (optionalZero a)

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || !(g.year == 2025 || g.year == 2026) || !g.incomes.isEmpty then [] else
  g.household.adults.zipIdx.filterMap fun (adult, i) =>
    let a := ((TaxKernel.K.«adults».arr (hhJ g)).toList)[i]?.getD Json.null
    if adult.selfEmployment > 0 || !facts a then none else
    --430(1.2)(1): «53 658 рублей за расчетный период2025года,
    --57 390 рублей за расчетный период2026года».
    let due : Int := if g.year == 2026 then 57390 else 53658
    some (flatCharge .sscSelf "Страховые взносы ИП: полный год деятельности без положительного дохода"
      due (event := s!"registered IP adult {i + 1}") (level := .social) (base := 0)
      (statute := "НК РФ ст.419(1)(2),423(1),430(1.2)(1),(3)-(5),(7)-(9): полный год регистрации и деятельности;53 658руб.2025,57 390руб.2026;Москва,общийрежим,обычныйпенсионныйстатус"))

def model (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++
    [{ name := "2300 ИП: полный год деятельности без положительного дохода",
       covers := [.sscSelf], run := fun _ g _ => charges g }] }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }
end RuGlobal.EntrepreneurFixed
