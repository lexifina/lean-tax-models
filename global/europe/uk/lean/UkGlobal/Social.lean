import UkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import UkGlobal.FamilyIds
import UkGlobal.ChargeIds

/-!
# UK 2025: employer social contributions (2200) and payroll taxes (3000)

Sources: SSCBA 1992 ss. 9, 9A and Social Security (Contributions) Regulations 2001 regs. 10-11, point in time 2025-07-01 and 2026-07-08; HMRC employer rates tables for 2025-26 and 2026-27 (owner-held copies, URLs, effective periods and hashes in owners/UK/REFEREE_NOTES.md).
* SSCBA s. 9(1): "as exceeds the current secondary threshold (or the prescribed equivalent)"; s. 9(2): "the secondary percentage is 15%". Reg. 11(3A)(b) annual equivalent for both years: "where the earnings period is a year, £5,000". Reg. 11(3A)(c) derives multi-week equivalents from the annual figure divided by 52.
* SSCBA s. 9A(3) table: "Under 21 0%". For an annual earnings period, reg. 11(3B)(b) states "where the earnings period is a year, £50,270"; reg. 11(3B)(c) derives multi-week equivalents from that annual figure divided by 52. SSCBA s. 9A(9) applies the secondary percentage to earnings above the threshold. HMRC tables publish these amounts for 6 April 2025-5 April 2026 and 6 April 2026-5 April 2027.
* Modelled: annual wages as a yearly earnings period; employer secondary NIC at 15% above £5,000; under-21 age input at 0% up to £50,270 then 15%. For one adult with age below 21, category M, positive `ukWeeklyPay`, and annual wages exactly 52 times that weekly amount, the model uses the weekly earnings period. The weekly upper secondary threshold is £967 in 2025-26 and 2026-27: the annual amount is “£50,270”, divided by 52, with a non-whole-pound equivalent “rounded up to the next whole pound”; HMRC publishes “£967 per week” for both years. Age is otherwise held constant for the year. Not modelled: other payroll frequencies, within-year age/category changes, Employment Allowance or the relevant-apprentice, veteran, Freeport and Investment Zone categories.
-/

namespace UkGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Secondary Class 1 NICs", sched := Schedule.ofList [(0, 0), (5000, 1500)], ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "SSCBA 1992 s. 9(1)-(2): 'as exceeds the current secondary threshold (or the prescribed equivalent)'; 'the secondary percentage is 15%'. SI 2001/1004 reg. 11(3A)(b): 'where the earnings period is a year, £5,000' for 2025-26 and 2026-27. HMRC: https://www.gov.uk/guidance/rates-and-thresholds-for-employers-2025-to-2026 ; https://www.gov.uk/guidance/rates-and-thresholds-for-employers-2026-to-2027")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let weeklyPay := TaxKernel.K.«ukWeeklyPay».int g.raw
    let weeklyM :=
      (g.year == 2025 || g.year == 2026) &&
      (g.household.adults.length == 1) &&
      decide (a.age < 21) &&
      (g.str? "ukNiCategory" == some "M") &&
      decide (0 < weeklyPay) &&
      (a.wages == 52 * weeklyPay)
    contribs.map fun (c, o, st) =>
      charge o c.name a.wages id
        -- SI 2001/1004 reg. 11(3B)(b)-(c), (4): annual UST “£50,270”; a weekly equivalent
        -- divides by 52 and rounds up to the next whole pound. HMRC's 2025-26 and 2026-27 pages
        -- publish “£967 per week”. Only the explicit one-adult, category-M, 52-identical-week path uses it.
        (fun x => if weeklyM then divR .down (52 * 1500 * pos (weeklyPay - 967)) BP
          else if (g.year == 2025 || g.year == 2026) && a.age < 21 then divR .down (1500 * pos (x - 50270)) BP else c.amount x)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
        (statute :=
          if weeklyM then
            if g.year == 2026 then
              "SSCBA 1992 s. 9(2): 'the secondary percentage is 15%'; s. 9A(3): 'Under 21 0%'; s. 9A(9): 'this section is not to apply to the earnings so far as they exceed that threshold (or the prescribed equivalent)'. SI 2001/1004 reg. 11(3B)(b)-(c), (4): 'where the earnings period is a year, £50,270'; 'dividing the figure in sub-paragraph (b) by 52'; if not whole pounds, 'shall be rounded up to the next whole pound', giving £967 weekly. HMRC 2026-27 employer rates: '£967 per week'; https://www.legislation.gov.uk/ukpga/1992/4/section/9/2025-07-01 ; https://www.legislation.gov.uk/ukpga/1992/4/section/9A/2026-07-08 ; https://www.legislation.gov.uk/uksi/2001/1004/regulation/11/2026-07-08 ; https://www.gov.uk/guidance/rates-and-thresholds-for-employers-2026-to-2027"
            else
              "SSCBA 1992 s. 9(2): 'the secondary percentage is 15%'; s. 9A(3): 'Under 21 0%'; s. 9A(9): 'this section is not to apply to the earnings so far as they exceed that threshold (or the prescribed equivalent)'. SI 2001/1004 reg. 11(3B)(b)-(c), (4): 'where the earnings period is a year, £50,270'; 'dividing the figure in sub-paragraph (b) by 52'; if not whole pounds, 'shall be rounded up to the next whole pound', giving £967 weekly. HMRC CA38 2025-26, category M: '£967 per week'; https://www.legislation.gov.uk/ukpga/1992/4/section/9/2025-07-01 ; https://www.legislation.gov.uk/ukpga/1992/4/section/9A/2025-07-01 ; https://www.legislation.gov.uk/uksi/2001/1004/regulation/11/2025-07-01 ; https://www.gov.uk/guidance/rates-and-thresholds-for-employers-2025-to-2026"
          else if g.year == 2026 && a.age < 21 then
            "SSCBA 1992 s. 9A(3): 'Under 21 0%'; s. 9A(9): age-related rate does not apply above the threshold. SI 2001/1004 reg. 11(3B)(b): 'where the earnings period is a year, £50,270' for 2026-27. https://www.legislation.gov.uk/ukpga/1992/4/section/9A/2026-07-08 ; https://www.legislation.gov.uk/uksi/2001/1004/regulation/11/2026-07-08 ; https://www.gov.uk/guidance/rates-and-thresholds-for-employers-2026-to-2027"
          else if g.year == 2025 && a.age < 21 then
            "SSCBA 1992 s. 9A(3): 'Under 21 0%'; s. 9A(9): age-related rate does not apply above the threshold. SI 2001/1004 reg. 11(3B)(b): 'where the earnings period is a year, £50,270' for 2025-26. https://www.legislation.gov.uk/ukpga/1992/4/section/9A/2025-07-01 ; https://www.legislation.gov.uk/uksi/2001/1004/regulation/11/2025-07-01 ; https://www.gov.uk/guidance/rates-and-thresholds-for-employers-2025-to-2026"
          else st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name (chargeId := some UkGlobal.ChargeIds.EmployerPayrollContribution) g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

/-- Finance Act2016 ss98-100: levy0.5% on the annual Class1 earnings bill less
15000 allowance. Sections101-102 permit allocation among connected employers.
https://www.legislation.gov.uk/ukpga/2016/24/part/6
https://www.gov.uk/guidance/pay-apprenticeship-levy
Default is a standalone employer entitled to the full allowance; the existing
company flag apprenticeshipLevyNoAllowance supplies an allocation of zero. -/
def apprenticeshipLevy (payroll allowance : Int) : Int :=
  divR .down (pos (50 * pos payroll - BP * max 0 allowance)) BP

def levyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 || g.entity != .company || g.company.payroll ≤ 0 then [] else
  [flatCharge .payroll "Apprenticeship Levy"
    (apprenticeshipLevy g.company.payroll (if g.company.flags.contains "apprenticeshipLevyNoAllowance" then 0 else 15000))
    (event := "payroll") (level := .central)
    (statute := "Finance Act2016 ss98-103; 0.5% annual Class1 pay bill less allocated levy allowance, standard15000")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", id := some UkGlobal.FamilyIds.fam22003000EmployerContributions, covers := [.sscEmployer, .payroll],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g ++ levyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["UK 2200/3000: legislation.gov.uk 2025-07-01"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household then ["Employment Allowance, relevant-apprentice, veteran, Freeport and Investment Zone rules are not modelled; under-21 status uses the supplied age held constant for the tax year; weekly earnings periods are modelled only for one category-M adult with positive ukWeeklyPay and wages equal to 52 identical weekly payments; other payroll periods and within-year age/category changes are not represented"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

  ++ (if g.year == 2025 && g.entity == .company && g.company.payroll > 0 then ["Apprenticeship Levy: payroll is assumed to be the full annual Class1 earnings bill. Standalone employer with full15000 allowance unless apprenticeshipLevyNoAllowance declares zero allocation; intermediate connected-company allocations and statutory s.103 entitlement determinations not represented."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 4000 == 0
#guard c0.amount 50000 == 6750

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard apprenticeshipLevy 3000000 15000 == 0
#guard apprenticeshipLevy 4000000 15000 == 5000
#guard apprenticeshipLevy 1000000 0 == 5000

end UkGlobal.Social
