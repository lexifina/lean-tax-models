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

/-- Law1/2022 art. 11 (2): employer share «(14%) أربعة عشر في المائة» (basis points). -/
def employerRateBp : Int := 1400
/-- Law1/2022 art. 11: «بما لا يزيد على (100,000) مائة ألف ريال» a month. -/
def monthlyCap : Int := 100000
/-- Law1/2022 art. 12 (1): «ألا يتجاوز بدل السكن مبلغ (6,000) ستة آلاف ريال شهرياً». -/
def housingCap : Int := 6000
/-- Law1/2022 art. 3 (1): «ألا يقل عمر المؤمّن عليه عن (18) ثماني عشرة سنة». -/
def minAge : Nat := 18
/-- Twelve contribution months in the year. -/
def months : Int := 12

def hasQatariAdult (g : CanonGlobal) : Bool :=
  g.household.adults.zipIdx.any (fun (_,k) => adultNationalityQa g k == "national")

def legacySocial : Family :=
  { name := "2200 GRSIA employer contribution", covers := [.sscEmployer],
    run := fun _ g _ =>
      if !hasQatariAdult g then [] else
      -- Law1/2022 art3: «ألا يقل عمر المؤمّن عليه عن (18) ثماني عشرة سنة».
      -- Applies to both employee and employer contributions in2025and2026.
      let insuredAdults := g.household.adults.zipIdx.map (fun (a,k) => if a.age < minAge || adultNationalityQa g k != "national" then { a with wages := 0 } else a)
      let insuredG : CanonGlobal := { g with household := { g.household with adults := insuredAdults } }
      employerOn "social insurance contribution (employer)" "Social Insurance Law 1/2022 art. 11 (14 %, QAR 100,000 a month)" employerRateBp (monthlyCap * months) insuredG }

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
    some (min monthlyCap (b+a+min h housingCap))
  else if p == "protectedSalary" && protectedSalary > monthlyCap then some protectedSalary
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
          [charge .sscEmployer "social insurance contribution (employer, declared salary)" (monthly*months) id
            (fun b => divR .down (employerRateBp*b*Int.ofNat g.company.employees) BP)
            (event := "company workforce") (level := .social) (bearer := .entity)
            (statute := "Law1/2022arts1-3,5,11-13: declareduniform12monthsQatariworkforce; housing6000/total100000monthlycaps,protectedpre-lawfixedsalaryorstatutoryexclusion")]
        else
          g.household.adults.zipIdx.map (fun (a,k) =>
            -- Law1/2022 art3: the supplied age also governs a declared salary.
            charge .sscEmployer "social insurance contribution (employer, declared salary)" (if a.age < minAge || adultNationalityQa g k != "national" then 0 else monthly*months) id
              (fun b => divR .down (employerRateBp*b) BP) (event := s!"adult {k+1}") (level := .social) (bearer := .employer)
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

/- Exact-value tests from Law1/2022 arts. 3 (1), 11, 12 (1) (law/qa_social_1_2022_current.txt).
Adult 1, 30 years, wages 1 500 000 > cap 100 000 x 12 = 1 200 000: 14 % x 1 200 000 = 168 000.
Adult 2, 17 years: under 18, nothing. Adult 3, 40 years, 777 777: 14 % x 777 777 = 108 888.78, rounded down 108 888.
At exactly 18 years and 500 000: 14 % x 500 000 = 70 000. -/
-- provenance: statute (Law1/2022 arts. 3 (1), 11 (2): 18 years, 14 %, QAR 100,000 a month; arithmetic in the docstring)
#guard ((legacySocial.run [] { id := "h", household := { id := "h", adults := [{ age := 30, wages := 1500000 }, { age := 17, wages := 500000 }, { age := 40, wages := 777777 }] } } []).map (·.due)) == [168000, 108888]
-- provenance: statute (Law1/2022 art. 3 (1) age 18 boundary, 14 % of 500 000 = 70 000)
#guard ((legacySocial.run [] { id := "h", household := { id := "h", adults := [{ age := 18, wages := 500000 }] } } []).map (·.due)) == [70000]

/- Art. 11 cap and art. 12 (1) housing cap: basic 90 000 + allowance 8 000 + min(7 000, 6 000) = 104 000, capped at 100 000;
basic 50 000 + allowance 3 000 + min(9 000, 6 000) = 59 000; art. 13: a protected salary must exceed 100 000. -/
-- provenance: statute (Law1/2022 arts. 11, 12 (1), 13; arithmetic in the docstring)
#guard contributionSalaryProfile { id := "h", year := 2026, household := { id := "h", year := 2026 }, raw := Lean.Json.mkObj [("qaSocialProfile", "ordinary"), ("qaSocialMonthlyBasic", (90000 : Int)), ("qaSocialMonthlyAllowance", (8000 : Int)), ("qaSocialMonthlyHousing", (7000 : Int))] } == some 100000
-- provenance: statute (Law1/2022 art. 12 (1) housing cap 6 000)
#guard contributionSalaryProfile { id := "h", year := 2026, household := { id := "h", year := 2026 }, raw := Lean.Json.mkObj [("qaSocialProfile", "ordinary"), ("qaSocialMonthlyBasic", (50000 : Int)), ("qaSocialMonthlyAllowance", (3000 : Int)), ("qaSocialMonthlyHousing", (9000 : Int))] } == some 59000
-- provenance: statute (Law1/2022 art. 13: protected salary above 100 000 only)
#guard contributionSalaryProfile { id := "h", year := 2026, household := { id := "h", year := 2026 }, raw := Lean.Json.mkObj [("qaSocialProfile", "protectedSalary"), ("qaSocialProtectedMonthlySalary", (100001 : Int))] } == some 100001 && contributionSalaryProfile { id := "h", year := 2026, household := { id := "h", year := 2026 }, raw := Lean.Json.mkObj [("qaSocialProfile", "protectedSalary"), ("qaSocialProtectedMonthlySalary", (100000 : Int))] } == none

end QaGlobal
