import TaxKernel.Global
import R5Common
import QaTax.Basic

/-!
# Qatar 2025 and 2026: employer social insurance contribution (2200)

Social Insurance Law No. 1 of 2022 (Al Meezan, 1.x `law/law-2022-1_social_insurance.txt`), art. 11: the
contribution on the contribution salary "بما لا يزيد على (100,000) مائة ألف ريال", 21 %, of which
"(14%) أربعة عشر في المائة، تُسددها جهة العمل". Insured persons are Qatari (art. 2-3); the household's `nationality`
(1.x convention: `national` default) selects them. Ceiling 100 000 a month = 1 200 000 a year.
-/

namespace QaGlobal
open TaxKernel TaxKernel.Global R5Common

def nationalityQa (g : CanonGlobal) : String := (g.str? "nationality").getD ((g.household.str? "nationality").getD "national")

def adultNationalityQa (g : CanonGlobal) (k : Nat) : String :=
  QaTax.adultNationality g.household k (nationalityQa g)

def hasQatariAdult (g : CanonGlobal) : Bool :=
  g.household.adults.zipIdx.any (fun (_,k) => adultNationalityQa g k == "national")

def legacySocial : Family :=
  { name := "2200 GRSIA employer contribution", covers := [.sscEmployer],
    run := fun _ g _ =>
      if !hasQatariAdult g then [] else
      -- Law1/2022 art3: «ألا يقل عمر المؤمّن عليه عن (18) ثماني عشرة سنة».
      -- Applies to both employee and employer contributions in2025and2026.
      let insuredAdults := g.household.adults.zipIdx.map (fun (a,k) => if a.age < 18 || adultNationalityQa g k != "national" then { a with wages := 0 } else a)
      let insuredG : CanonGlobal := { g with household := { g.household with adults := insuredAdults } }
      employerOn "social insurance contribution (employer)" "Social Insurance Law 1/2022 art. 11 (14 %, QAR 100,000 a month)" 1400 1200000 insuredG }

/-- Law1/2022 arts1-3,5,11-13: declared full-year Qatari contribution salary.
https://almeezan.qa/legislations/ff5e6696-5502-42af-b342-c2f9882cec6a
All profile eligibility and salary components are supplied facts.
Law remains in force for both keys: Ministry consolidated record read 2026-11-26;
source hashes, Arabic operative text and conditions: global/owners/QA/SOURCES.md. -/
def contributionSalaryProfile (g : CanonGlobal) : Option Int :=
  if (g.year != 2025 && g.year != 2026) ||
      (if g.entity == .company then nationalityQa g != "national" else !hasQatariAdult g) then none else
  let p := (g.str? "qaSocialProfile").getD ""
  let b := (g.raw.getObjValAs? Int "qaSocialMonthlyBasic").toOption.getD 0
  let a := (g.raw.getObjValAs? Int "qaSocialMonthlyAllowance").toOption.getD 0
  let h := (g.raw.getObjValAs? Int "qaSocialMonthlyHousing").toOption.getD 0
  let protectedSalary := (g.raw.getObjValAs? Int "qaSocialProtectedMonthlySalary").toOption.getD 0
  if p == "ordinary" && b >= 0 && a >= 0 && h >= 0 then
    some (min 100000 (b+a+min h 6000))
  else if p == "protectedSalary" && protectedSalary > 100000 then some protectedSalary
  else if p == "" && (QaTax.protectedMonthly g.household).isSome then QaTax.protectedMonthly g.household
  else if p == "" && QaTax.excludedCivilProfile g.household then some 0
  else if ["under18","notRegularYear","military","betterPension","excludedEmployerFamily"].contains p then some 0
  else none

def social : Family :=
  { legacySocial with run := fun args g ts =>
      match contributionSalaryProfile g with
      | none => legacySocial.run args g ts
      | some monthly =>
        if g.entity == .company then
          [charge .sscEmployer "social insurance contribution (employer, declared salary)" (monthly*12) id
            (fun b => divR .down (1400*b*Int.ofNat g.company.employees) BP)
            (event := "company workforce") (level := .social) (bearer := .entity)
            (statute := "Law1/2022arts1-3,5,11-13: declareduniform12monthsQatariworkforce; housing6000/total100000monthlycaps,protectedpre-lawfixedsalaryorstatutoryexclusion")]
        else
          g.household.adults.zipIdx.map (fun (a,k) =>
            -- Law1/2022 art3: the supplied age also governs a declared salary.
            charge .sscEmployer "social insurance contribution (employer, declared salary)" (if a.age < 18 || adultNationalityQa g k != "national" then 0 else monthly*12) id
              (fun b => divR .down (1400*b) BP) (event := s!"adult {k+1}") (level := .social) (bearer := .employer)
              (statute := "Law1/2022arts1-3,5,11-13: declared12monthsQatariinsured; housing6000/total100000monthlycaps,protectedpre-lawfixedsalaryorstatutoryexclusion")) }

def socialUnsupported (g : CanonGlobal) : List String :=
  if (contributionSalaryProfile g).isSome then
    let p := (g.str? "qaSocialProfile").getD ""
    if g.entity == .household &&
        (["notRegularYear", "excludedEmployerFamily"].contains p ||
          (p == "" && QaTax.excludedCivilProfile g.household)) then
      ["Law1/2022arts2(II)(2),3(2): supplied complete civil coverage exclusion applies to employee and employer contributions; family relationship alone or part-year wages do not establish this exception. Other pension arrangements are outside this calculation."]
    else if g.entity == .household &&
        (((g.str? "qaSocialProfile").getD "" == "protectedSalary") ||
          ((g.str? "qaSocialProfile").getD "" == "" && (QaTax.protectedMonthly g.household).isSome)) then
      ["Qatari protected salary profile: qualification and continued salary fixed at19April2022 supplied, without a fall below the statutory limit; twelve covered months. Employee7% uses qualified wages up to the declared protected annual ceiling; employer14% uses the declared salary. GCC coordination, subsidies, leave and partial-year rules unrepresented."]
    else
      ["Qatari salary profile: final legal qualification and basic/social/housing components supplied; constant twelve months. Grandfathered salary must have qualified before commencement. GCC coordination, government subsidy, sickness, termination and partial-year rules unrepresented; employee/PIT retains prior treatment."]
  else if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
  (if nationalityQa g == "gcc" then ["GCC national: home state's scheme (not modelled)"] else [])

end QaGlobal
