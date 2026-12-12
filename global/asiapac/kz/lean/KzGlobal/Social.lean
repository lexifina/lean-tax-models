import KzGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Kazakhstan 2025 employer social-contribution and payroll-tax families (2200, 3000).
The company branch below models the dated statutory base, floor, ceiling, rate and employer-pension exemptions for the
declared full-year equal-pay input. The existing adult-wage branch remains separate from company payroll and keeps its
annual-wage convention. Statute versions, original-language operative words and unsupported conditions are recorded in
`global/owners/KZ/FIXES.md`.
-/

namespace KzGlobal.Social
open TaxKernel TaxKernel.Global

/-- Social Code art. 251 п. 2 (2025 text): 50 МЗП (85 000) a month, on the year's wages (2025 fix, builder 6). -/
def opvrCap25 : Int := 50 * 85000 * 12


/-! Official text basis for the 2025 company figures (the dated Adilet copies and SHA-256 hashes are listed in
`global/owners/KZ/FIXES.md` before this edit): Social Code arts. 244(1), 245(1): “с 1 января 2025 года – 5 процентов”,
“расходы работодателя, выплачиваемые им в виде доходов в качестве оплаты труда”, “не должен превышать 7-кратный
минимальный размер заработной платы”, and, below it, “исчисляются, уплачиваются исходя из минимального размера
заработной платы”. Article 249(1)(1): “10 процентов” and “от одного агента не должен превышать 50-кратный”; art.
251(1)-(2): “2,5 процента”, “не менее минимального размера заработной платы” and “не должен превышать 50-кратный”.
Article 248(6) contains the listed employer-pension exemptions. OSMS Law arts. 27(1), 29(3): “3 процентов” and the
employer “10-кратный минимальный размер заработной платы” ceiling. Tax Code arts. 484(3)-(4), 485(1), 486(3):
exclude employee OPV/OSMS, set a payer-object “14-кратного размера месячного расчетного показателя” floor,
“11 процентов”, then offset social contributions. Budget Law 141-VIII art. 9: “минимальный размер заработной платы –
85 000 тенге” and “месячный расчетный показатель – 3 932 тенге”. -/

def employerFullYearFlag (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«kzEmployerFullYear».name with
  | .ok (.bool b) => b
  | _ => false

def employerPensionCategory (g : CanonGlobal) : String :=
  match g.raw.getObjVal? TaxKernel.K.«kzPensionEmployerCategory».name with
  | .ok (.str s) => s
  | _ => ""

def employerPensionCategoryKnown (g : CanonGlobal) : Bool :=
  ["eligible", "bornBefore1975", "retirementAge", "permanentDisabilityIorII",
   "designatedService", "servicePension", "judicialMaintenance"].contains (employerPensionCategory g)

def employerPensionEligible (g : CanonGlobal) : Bool := employerPensionCategory g == "eligible"

/-- SC248(6): ordinary employees are covered except the listed statuses,
including “лиц, родившихся до 1 января 1975 года”. Explicit age50 in2025 or
51 in2026 cannot alone distinguish the birth cutoff; an eligible declaration
supplies that fact. No age is inferred from a missing raw field. -/
def householdPensionBirthBoundary (g : CanonGlobal) : Int :=
  if g.year == 2025 then 50 else 51

def householdEmployerPensionEligible (g : CanonGlobal) (_a : Adult) (i : Nat) : Bool :=
  let age := TaxKernel.K.«age».int (KzTax.OwnSocial.adultRaw g.household i) (-1)
  let boundary := householdPensionBirthBoundary g
  let category := employerPensionCategory g
  if category == "eligible" then age < 0 || age <= boundary
  else if category != "" then false
  else age >= 18 && age < boundary

def householdEmployerPensionNotes (g : CanonGlobal) : List String :=
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    if a.wages <= 0 then [] else
    let age := TaxKernel.K.«age».int (KzTax.OwnSocial.adultRaw g.household i) (-1)
    let category := employerPensionCategory g
    let boundary := householdPensionBirthBoundary g
    if category == "eligible" && age > boundary then
      [s!"adult {i + 1}: stated eligible category contradicts age proving birth before1975; SC248(6)(6) employer pension exemption applied"]
    else if category != "" && !employerPensionCategoryKnown g then
      [s!"adult {i + 1}: 2200 employer pension unsupported for unknown kzPensionEmployerCategory"]
    else if category == "" && (age < 18 || age == boundary) then
      [s!"adult {i + 1}: 2200 employer pension needs explicit working age or statutory eligibility at the1975birth cutoff; amount unsupported"]
    else []

def companyMonthlyWage? (g : CanonGlobal) : Option Int :=
  if g.company.employees == 0 then none else
    let divisor : Int := 12 * Int.ofNat g.company.employees
    if g.company.payroll > 0 && g.company.payroll % divisor == 0 then
      some (g.company.payroll / divisor)
    else none

def fullYearCompanyMonthlyWage? (g : CanonGlobal) : Option Int :=
  if employerFullYearFlag g then companyMonthlyWage? g else none

/-- Annual whole-KZT company base for a uniform monthly per-worker wage. -/
def companyAnnualBase (monthly floor cap : Int) (employees : Nat) : Int :=
  12 * Int.ofNat employees * min (max monthly floor) cap

def companyEmployeeOpvAnnual (monthly cap : Int) (employees : Nat) : Int :=
  divR .down (1000 * min (pos monthly) cap * 12 * Int.ofNat employees) BP

def companyEmployeeVosmsAnnual (monthly cap : Int) (employees : Nat) : Int :=
  divR .down (200 * min (pos monthly) cap * 12 * Int.ofNat employees) BP

def companyProfileNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then householdEmployerPensionNotes g
  else if g.company.payroll <= 0 then [] else
    match fullYearCompanyMonthlyWage? g with
    | none =>
      ["3000 grade C: company social-tax profile requires kzEmployerFullYear and annual payroll divisible by employees × 12"] ++
        (if employerPensionCategory g == "eligible" || !employerPensionCategoryKnown g then
          ["2200 grade C: employer-pension amount requires a supported full-year monthly-pay profile and a known kzPensionEmployerCategory"]
         else [])
    | some _ =>
      if employerPensionCategoryKnown g then []
      else ["2200 grade C: employer-pension eligibility not inferred from a missing or unknown kzPensionEmployerCategory"]

/-- Social Code 2025 art.245(7)(3) excludes TC2017art.484(3)(1):
“обязательные пенсионные взносы”; art.249(1)(1): “10 процентов”, 50-MZP cap.
Subtract employee OPV before applying the art.245(1) monthly 1-to-7-MZP bounds. -/
def companySocialFundBase25 (monthly : Int) (employees : Nat) : Int :=
  let opvMonthly := divR .down (1000 * min (pos monthly) (50 * 85000)) BP
  companyAnnualBase (pos (monthly - opvMonthly)) 85000 595000 employees

def companyContributions25 (g : CanonGlobal) : List Charge :=
  match fullYearCompanyMonthlyWage? g with
  | none => []
  | some monthly =>
    let employees := g.company.employees
    let annualPay := g.company.payroll
    let socialBase := companySocialFundBase25 monthly employees
    let pensionBase := companyAnnualBase monthly 85000 4250000 employees
    let healthBase := 12 * Int.ofNat employees * min monthly (10 * 85000)
    let pension := if employerPensionEligible g then
      [charge .sscEmployer "ОПВР (employer 2.5 %)" annualPay (fun _ => pensionBase)
        (fun b => divR .down (250 * b) BP) (event := "company payroll") (level := .social)
        (bearer := .employer) (statute := "Social Code (2023) arts. 248(6), 251(1)-(2); 2025 rate 2.5 %, base 1-50 MZP/month")]
      else []
    [charge .sscEmployer "Социальные отчисления (5 %)" annualPay (fun _ => socialBase)
      (fun b => divR .down (500 * b) BP) (event := "company payroll") (level := .social)
      (bearer := .employer) (statute := "Social Code (2023) arts. 244(1), 245(1),(7)(3); TC2017art.484(3)(1); 2025 rate 5 %, employee OPV excluded, 1-7 MZP/month")]
    ++ pension
    ++ [charge .sscEmployer "ОСМС (employer 3 %)" annualPay (fun _ => healthBase)
      (fun b => divR .down (300 * b) BP) (event := "company payroll") (level := .social)
      (bearer := .employer) (statute := "Law on OSMS (2015) arts. 27(1), 29(3); 2025 rate 3 %, employer cap 10 MZP/month")]

def companySocialTax25 (g : CanonGlobal) : List Charge :=
  match fullYearCompanyMonthlyWage? g with
  | none => []
  | some monthly =>
    let employees := g.company.employees
    let annualPay := g.company.payroll
    let opv := companyEmployeeOpvAnnual monthly (50 * 85000) employees
    let vosms := companyEmployeeVosmsAnnual monthly (10 * 85000) employees
    -- TC2017 art.484(2)(1),(4): “по доходам работника”; “14-кратного” monthly base for each worker.
    let objectBase := max (pos (annualPay - opv - vosms)) (12 * 14 * 3932 * Int.ofNat employees)
    let socialBase := companySocialFundBase25 monthly employees
    let socialContributions := divR .down (500 * socialBase) BP
    [charge .payroll "Социальный налог (11 %)" annualPay (fun _ => objectBase)
      (fun b => divR .down (1100 * b) BP) socialContributions false "company payroll" .central .employer
      "Tax Code 2017 arts. 484(2)-(4), 485(1), 486(3); 2025 rate 11 %, OPV/VOSMS exclusions, 14-MRP floor per worker per month, less social contributions"]

/-- 2025 Social Code art. 245(1): contributions “исчисляются, уплачиваются исходя из минимального размера заработной платы”; the monthly base “не должен превышать 7-кратный минимальный размер заработной платы”. Budget Law 141-VIII art. 9: “минимальный размер заработной платы – 85 000 тенге”. -/
def householdSocialFundBase25 (annualWage : Int) : Int :=
  let monthly : Int := pos annualWage / 12
  companySocialFundBase25 monthly 1 -- art.245(7)(3) excludes TC2017art.484(3)(1) employee OPV

/-- OSMS Law art. 29(3) in 2025: employer object `не должен превышать 10-кратный минимальный размер заработной платы`; the annual cap is 10 × 85,000 × 12. -/
-- SC243 final paragraph,248(6): statutory retirement age exempts Fund and OPVR.
-- OSMS26(1)(7),27(3)(1): actual pension recipients exempt from employer medical payment.
def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer, .sscSelf, .sscEmployee],
    run := fun _ g _ => if g.entity == .company then companyContributions25 g else
      ((g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && KzTax.OwnSocial.retirementAge? a (KzTax.OwnSocial.adultRaw g.household k) == some false).map fun (a, k) =>
        charge .sscEmployer "Социальные отчисления (5 %)" a.wages (fun w => householdSocialFundBase25 w) (fun b => divR .down (500 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Code (2023) arts. 244(1), 245(1),(7)(3); TC2017art.484(3)(1); 2025 5 %, employee OPV excluded, annualized 1-7 MZP monthly base"))
      ++ ((g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && KzTax.OwnSocial.retirementAge? a (KzTax.OwnSocial.adultRaw g.household k) == some false && householdEmployerPensionEligible g a k).map fun (a, k) =>
          charge .sscEmployer "ОПВР (employer 2.5 %)" a.wages (fun w => min (max (pos w) (12 * 85000)) opvrCap25) (fun b => divR .down (250 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Code (2023) arts. 248(6), 251(1)-(2); 2025 2.5 %, 1-50 MZP monthly base, annualized over 12 equal months"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0 && a.pension <= 0).map fun (a, k) =>
        charge .sscEmployer "ОСМС (employer 3 %)" a.wages (fun w => min (pos w) 10200000) (fun b => divR .down (300 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "OSMS arts.26(1)(7),27(3)(1),29: actual pension recipients exempt; ordinary single-employer medical contribution"))
      ++ KzTax.OwnSocial.charges g }

/-- 2025 Tax Code art. 484(4): the monthly object uses the “14-кратного размера месячного расчетного показателя” floor; Budget Law 141-VIII art. 9: “месячный расчетный показатель – 3 932 тенге”. -/
def householdSocialTaxBase25 (annualWage : Int) (retired : Bool := false) (pensionRecipient : Bool := false) : Int :=
  let monthly : Int := pos annualWage / 12
  -- SC248(3)(1), OSMS26(1)(7),28(7)(1): deduct contributions actually payable.
  let opvMonthly := if retired then 0 else divR .down (1000 * min monthly (50 * 85000)) BP
  let vosmsMonthly := if pensionRecipient then 0 else divR .down (200 * min monthly (10 * 85000)) BP
  let opv := 12 * opvMonthly
  let vosms := 12 * vosmsMonthly
  max (pos (annualWage - opv - vosms)) (12 * 14 * 3932)

def householdSocialFundDue25 (annualWage : Int) : Int :=
  divR .down (500 * householdSocialFundBase25 annualWage) BP

def socTax (w : Int) (retired : Bool := false) (pensionRecipient : Bool := false) : Int :=
  -- TC486(3): offset only Fund contributions payable; SC243 exempts retirement age.
  pos (divR .down (1100 * householdSocialTaxBase25 w retired pensionRecipient) BP -
    (if retired then 0 else householdSocialFundDue25 w))
def socTaxF : Family :=
  { name := "3000 social tax", covers := [.payroll],
    run := fun _ g _ => if g.entity == .company then companySocialTax25 g else ((g.household.adults.zipIdx.filter fun (a, i) => a.wages > 0 && (KzTax.OwnSocial.retirementAge? a (KzTax.OwnSocial.adultRaw g.household i)).isSome).map fun (a, i) =>
      charge .payroll "Социальный налог (11 %)" a.wages id (fun w => socTax w
        ((KzTax.OwnSocial.retirementAge? a (KzTax.OwnSocial.adultRaw g.household i)).getD false) (a.pension > 0)) (event := s!"adult {i + 1}") (bearer := .employer) (statute := "Tax Code 2017 arts. 484(2)-(4), 485(1), 486(3); 2025 rate 11 %, OPV/VOSMS exclusions, one 14-MRP payer floor, OPV-excluded Social Fund offset")) ++ KzTax.OwnSocial.socialTaxCharges g }

def families : List Family := [fam0, socTaxF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := companyProfileNotes g ++ (if g.entity == .company then [] else KzTax.OwnSocial.employeeNotes g.household ++ KzTax.OwnSocial.notes g.household)


private def hhCategory (w : Int) (category : String) : CanonGlobal :=
  { id := "t", household := { id := "t", adults := [{ wages := w }] },
    raw := Lean.Json.mkObj [("kzPensionEmployerCategory", Lean.Json.str category)] }
private def hh (w : Int) : CanonGlobal := hhCategory w "eligible"

private def testCompany25 (payroll : Int) (employees : Nat := 1) (category : String := "eligible") : CanonGlobal :=
  { id := "company-test", entity := .company, household := { id := "company-test" },
    company := { payroll := payroll, employees := employees },
    raw := Lean.Json.mkObj [("kzEmployerFullYear", Lean.Json.bool true),
      ("kzPensionEmployerCategory", Lean.Json.str category)] }

-- Company full-year boundary inputs: the ordinary profile runs independently of household payroll outputs.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] (testCompany25 12000) []).map (·.due) == [51000, 25500, 360]
#guard (socTaxF.run [] (testCompany25 12000) []).map (·.due) == [21663]
#guard (fam0.run [] (testCompany25 1200000) []).map (·.due) == [54000, 30000, 36000] -- art245(7)(3): OPV-excluded monthly base90000
#guard (socTaxF.run [] (testCompany25 1200000) []).map (·.due) == [62160] -- TC486(3): offset the corrected Social Fund payment
#guard (fam0.run [] (testCompany25 12000 1 "bornBefore1975") []).map (·.due) == [51000, 360]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] (hh 1000000) []).map (·.due) == [51000, 25500, 30000]
#guard (fam0.run [] (hh 12000) []).map (·.due) == [51000, 25500, 360]
#guard (fam0.run [] (hhCategory 480000 "bornBefore1975") []).map (·.due) == [51000, 14400]
#guard (fam0.run [] (hhCategory 480000 "unknown") []).map (·.due) == [51000, 14400]
#guard (unsupported [] (hhCategory 480000 "unknown")).length == 1
#guard socTax 1000000 == 45801
#guard socTax 12000 == 21663
-- 2025 fix (builder 6): ОПВР base capped at 51 000 000 a year (art. 251 п. 2); СО and ОСМС caps as before
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard opvrCap25 == 51000000
#guard (fam0.run [] (hh 51000000) []).map (·.due) == [357000, 1275000, 306000]
#guard (fam0.run [] (hh 60000000) []).map (·.due) == [357000, 1275000, 306000]
#guard (fam0.run [] (hh 50000000) []).map (·.due) == [357000, 1250000, 306000]

end KzGlobal.Social
