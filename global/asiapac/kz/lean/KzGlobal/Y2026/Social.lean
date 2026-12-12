import KzGlobal.Social

/-!
# Kazakhstan 2026: employer social contributions, pension contribution, OSMS (2200).
For the company profile below, Social Code art. 251(1)-(2) uses a 3.5 % employer-pension rate from 2026 and a monthly
base from 1 to 50 MZP. Social Code art. 244(1) keeps the 5 % social-contribution rate; art. 245(1) now reduces the
employer wage base by employee OPV before the 1-7 MZP monthly floor/cap. OSMS Law art. 27(1), (2-2) keeps the 3 %
employer rate and raises its cap to 40 MZP/month effective 2026; the 2025 employer cap is 10 MZP/month. Dated official
texts, operative Russian words, annual values and scope limitations are recorded before edit in
`global/owners/KZ/FIXES.md`.
-/
namespace KzGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

/-- art. 251 п. 2: 50 МЗП a month (85 000), on the year's wages. -/
def opvrCap26 : Int := 50 * 85000 * 12


/-! Official 2026 text basis (the dated Adilet copies and SHA-256 hashes are listed in `global/owners/KZ/FIXES.md`):
Social Code arts. 244(1), 245(1): “5 процентов”; the object is “дохода работника ... минус обязательные пенсионные
взносы”; its floor/cap are the “минимального размера заработной платы” and “7-кратный” thresholds. Articles
249(1)(1), 251(1)-(2): OPV “10 процентов” and a 50-fold ceiling; OPVR “3,5 процента” from 2026 and a monthly
base from one to 50 MZP. OSMS Law art. 27(1), (2-2): “3 процентов” and a “40-кратный минимальный размер заработной
платы” employer ceiling. Articles 28(1), (5-2): employee “2 процентов” and “20-кратный” cap. Tax Code arts. 556(2)-(3),
557(1), 558(1): OPV/OSMS exclusions, a payer-object “14-кратного месячного расчетного показателя” floor, “6 процентов”,
and no social-contribution offset. Budget Law 239-VIII art. 7: “минимальный размер заработной платы – 85 000 тенге”
and “месячный расчетный показатель – 4 325 тенге”. -/

-- Social Code 2026art245(1) expressly says “минус обязательные пенсионные взносы”.
-- The ordinary OPV exclusion already applied in 2025 via art245(7)(3)/TC484(3)(1).
def companyContributions26 (g : CanonGlobal) : List Charge :=
  match KzGlobal.Social.fullYearCompanyMonthlyWage? g with
  | none => []
  | some monthly =>
    let employees := g.company.employees
    let annualPay := g.company.payroll
    let opvMonthly := divR .down (1000 * min (pos monthly) (50 * 85000)) BP
    let socialBase := KzGlobal.Social.companyAnnualBase (pos (monthly - opvMonthly)) 85000 595000 employees
    let pensionBase := KzGlobal.Social.companyAnnualBase monthly 85000 4250000 employees
    let healthBase := 12 * Int.ofNat employees * min monthly (40 * 85000)
    let pension := if KzGlobal.Social.employerPensionEligible g then
      [charge .sscEmployer "ОПВР (employer 3.5 %)" annualPay (fun _ => pensionBase)
        (fun b => divR .down (350 * b) BP) (event := "company payroll") (level := .social)
        (bearer := .employer) (statute := "Social Code (2023) arts. 248(6), 251(1)-(2); 2026 rate 3.5 %, base 1-50 MZP/month")]
      else []
    [charge .sscEmployer "Социальные отчисления (5 %)" annualPay (fun _ => socialBase)
      (fun b => divR .down (500 * b) BP) (event := "company payroll") (level := .social)
      (bearer := .employer) (statute := "Social Code (2023) arts. 244(1), 245(1); 2026 rate 5 %, OPV-reduced base, 1-7 MZP/month")]
    ++ pension
    ++ [charge .sscEmployer "ОСМС (employer 3 %)" annualPay (fun _ => healthBase)
      (fun b => divR .down (300 * b) BP) (event := "company payroll") (level := .social)
      (bearer := .employer) (statute := "Law on OSMS (2015) arts. 27(1), 27(2-2); 2026 rate 3 %, employer cap 40 MZP/month")]

def companySocialTax26 (g : CanonGlobal) : List Charge :=
  match KzGlobal.Social.fullYearCompanyMonthlyWage? g with
  | none => []
  | some monthly =>
    let annualPay := g.company.payroll
    let employees := g.company.employees
    let opv := KzGlobal.Social.companyEmployeeOpvAnnual monthly (50 * 85000) employees
    let vosms := KzGlobal.Social.companyEmployeeVosmsAnnual monthly (20 * 85000) employees
    -- TC2025 art.556(1)(1),(3): “по доходам работника”; “14-кратного” monthly base for each worker.
    let objectBase := max (pos (annualPay - opv - vosms)) (12 * 14 * 4325 * Int.ofNat employees)
    [charge .payroll "Социальный налог (6 %)" annualPay (fun _ => objectBase)
      (fun b => divR .down (600 * b) BP) (event := "company payroll") (level := .central)
      (bearer := .employer) (statute := "Tax Code 2025 arts. 556(1)-(3), 557(1), 558(1); 2026 rate 6 %, OPV/VOSMS exclusions, 14-MRP floor per worker per month, no social-contribution offset")]

/-- 2026 Social Code art. 245(1): the base is income “минус обязательные пенсионные взносы”; the 1-MZP floor and “7-кратный минимальный размер заработной платы” ceiling remain. Budget Law 239-VIII art. 7: “минимальный размер заработной платы – 85 000 тенге”. -/
def householdSocialFundBase26 (annualWage : Int) : Int :=
  let monthly : Int := pos annualWage / 12
  let opvMonthly := divR .down (1000 * min monthly (50 * 85000)) BP
  KzGlobal.Social.companyAnnualBase (pos (monthly - opvMonthly)) 85000 595000 1

-- SC243 final paragraph,248(6): statutory retirement age exempts Fund and OPVR.
-- OSMS26(1)(7),27(3)(1): actual pension recipients exempt from employer medical payment.
def fam26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer, .sscSelf, .sscEmployee],
    run := fun _ g _ => if g.entity == .company then companyContributions26 g else
      ((g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && KzTax.OwnSocial.retirementAge? a (KzTax.OwnSocial.adultRaw g.household k) == some false).map fun (a, k) =>
        charge .sscEmployer "Социальные отчисления (5 %)" a.wages (fun w => householdSocialFundBase26 w) (fun b => divR .down (500 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Code (2023) arts. 244(1), 245(1); 2026 5 %, monthly OPV-reduced base, 1-7 MZP/month"))
      ++ ((g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && KzTax.OwnSocial.retirementAge? a (KzTax.OwnSocial.adultRaw g.household k) == some false && KzGlobal.Social.householdEmployerPensionEligible g a k).map fun (a, k) =>
          charge .sscEmployer "ОПВР (employer 3.5 %)" a.wages (fun w => min (max (pos w) (12 * 85000)) opvrCap26) (fun b => divR .down (350 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Code (2023) arts. 248(6), 251(1)-(2); 2026 3.5 %, 1-50 MZP monthly base, annualized over 12 equal months"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0 && a.pension <= 0).map fun (a, k) =>
        charge .sscEmployer "ОСМС (employer 3 %)" a.wages (fun w => min (pos w) 40800000) (fun b => divR .down (300 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "OSMS arts.26(1)(7),27(3)(1),29: actual pension recipients exempt; ordinary single-employer medical contribution"))
      ++ KzTax.OwnSocial.charges g }

def families26 : List Family := [fam26]

private def hhCategory (w : Int) (category : String) : CanonGlobal :=
  { id := "t", household := { id := "t", adults := [{ wages := w }] }, year := 2026,
    raw := Lean.Json.mkObj [("kzPensionEmployerCategory", Lean.Json.str category)] }
private def hh (w : Int) : CanonGlobal := hhCategory w "eligible"


private def testCompany26 (payroll : Int) (category : String := "eligible") : CanonGlobal :=
  { id := "company-test", year := 2026, entity := .company, household := { id := "company-test", year := 2026 },
    company := { payroll := payroll, employees := 1 },
    raw := Lean.Json.mkObj [("kzEmployerFullYear", Lean.Json.bool true),
      ("kzPensionEmployerCategory", Lean.Json.str category)] }

-- 2026 company checks at the same monthly-wage boundaries as the 2025 company guards.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam26.run [] (testCompany26 12000) []).map (·.due) == [51000, 35700, 360]
#guard (companySocialTax26 (testCompany26 12000)).map (·.due) == [43596]
#guard (fam26.run [] (testCompany26 1200000) []).map (·.due) == [54000, 42000, 36000]
#guard (companySocialTax26 (testCompany26 1200000)).map (·.due) == [63360]
#guard (fam26.run [] (testCompany26 12000 "bornBefore1975") []).map (·.due) == [51000, 360]


-- ОПВР 3.5 % in 2026, 2.5 % in 2025; the other two unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam26.run [] (hh 1000000) []).map (·.due) == [51000, 35700, 30000]
#guard (fam26.run [] (hh 12000) []).map (·.due) == [51000, 35700, 360]
#guard (fam26.run [] (hhCategory 480000 "designatedService") []).map (·.due) == [51000, 14400]
#guard (fam26.run [] (hhCategory 480000 "unknown") []).map (·.due) == [51000, 14400]
#guard (KzGlobal.Social.fam0.run [] (hh 1000000) []).map (·.due) == [51000, 25500, 30000]
-- art. 251 п. 2 cap: 51 000 000 a year (both sides)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard opvrCap26 == 51000000
#guard (fam26.run [] (hh 51000000) []).map (·.due) == [357000, 1785000, 1224000]
#guard (fam26.run [] (hh 60000000) []).map (·.due) == [357000, 1785000, 1224000]
#guard (fam26.run [] (hh 50000000) []).map (·.due) == [357000, 1750000, 1224000]

/-! ## 3000 social tax (research kz 12, reviewer RX, B)
Tax Code 2025 art. 557 п. 1: 6 % of the employer's payroll from 1.1.2026 (9.5 % in 2025), no longer reduced by the social contributions;
minimum monthly base 14 МРП (МРП 2026 = 4 325: 60 550 a month), no ceiling. Read on the year's wages: base at least 12 × 60 550 = 726 600
(the exception for the month of hire or dismissal is not modelled). The 1.8 % rate for agricultural producers is not applied (no input). -/

/-- Minimum yearly base: 12 months of 14 × МРП 4 325. -/
def socTaxFloor26 : Int := 12 * 14 * 4325

/-- 2026 Tax Code art. 556(2)-(3): subtract “обязательные пенсионные взносы” and “взносы на обязательное социальное медицинское страхование”; apply the “14-кратного месячного расчетного показателя” floor. Budget Law 239-VIII art. 7: “месячный расчетный показатель – 4 325 тенге”. -/
def householdSocialTaxBase26 (annualWage : Int) (retired : Bool := false) (pensionRecipient : Bool := false) : Int :=
  let monthly : Int := pos annualWage / 12
  -- SC248(3)(1), OSMS26(1)(7),28(7)(1): deduct contributions actually payable.
  let opvMonthly := if retired then 0 else divR .down (1000 * min monthly (50 * 85000)) BP
  let vosmsMonthly := if pensionRecipient then 0 else divR .down (200 * min monthly (20 * 85000)) BP
  max (pos (annualWage - 12 * opvMonthly - 12 * vosmsMonthly)) socTaxFloor26

def socTaxF26 : Family :=
  { name := "3000 social tax", covers := [.payroll],
    run := fun _ g _ => if g.entity == .company then companySocialTax26 g else ((g.household.adults.zipIdx.filter fun (a, i) => a.wages > 0 && (KzTax.OwnSocial.retirementAge? a (KzTax.OwnSocial.adultRaw g.household i)).isSome).map fun (a, i) =>
      charge .payroll "Социальный налог (6 %)" a.wages (fun w => householdSocialTaxBase26 w
        ((KzTax.OwnSocial.retirementAge? a (KzTax.OwnSocial.adultRaw g.household i)).getD false) (a.pension > 0)) (fun b => divR .down (600 * b) BP) (event := s!"adult {i + 1}") (bearer := .employer) (statute := "Tax Code 2025 (No. 214-VIII) arts. 556(2)-(3), 557(1), 558(1); 2026 6 %, OPV/VOSMS exclusions, 14-MRP payer floor, no contribution offset")) ++ KzTax.OwnSocial.socialTaxCharges g }

def notes26 (g : CanonGlobal) : List String :=
  KzGlobal.Social.companyProfileNotes g ++ (if g.entity == .company then [] else KzTax.OwnSocial.employeeNotes g.household ++ KzTax.OwnSocial.notes g.household) ++
    (if g.entity != .company && g.household.adults.any (fun a => a.wages > 0) then
      ["3000 social tax: the 1.8 % rate for agricultural producers and processors is not applied (no input); the minimum base of 14 МРП a month is read on the year's wages (12 months), without the exception for the month of hire or dismissal"]
     else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KzGlobal.Y2026.Social.notes26 (hhCategory 480000 "unknown")).length == 2

-- 6 % of the wages, floor 726 600 a year (60 550 a month), no reduction by the social contributions (2025: 9.5 % of 90 % less 5 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard socTaxFloor26 == 726600
#guard (socTaxF26.run [] (hh 1000000) []).map (·.due) == [52800]
#guard (socTaxF26.run [] (hh 12000) []).map (·.due) == [43596]
#guard (socTaxF26.run [] (hh 500000) []).map (·.due) == [43596]
#guard (socTaxF26.run [] (hh 726600) []).map (·.due) == [43596]
#guard (socTaxF26.run [] (hh 0) []).length == 0
#guard (KzGlobal.Social.socTaxF.run [] (hh 1000000) []).map (·.due) == [45801]
#guard (notes26 (hh 1000000)).length == 1

end KzGlobal.Y2026.Social
