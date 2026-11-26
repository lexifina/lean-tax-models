import UkGlobal.Pit

/-!
# UK 2025: employer social contributions (2200) and payroll taxes (3000)

Source: legislation.gov.uk point in time 2025-07-01: SSCBA 1992 s. 9, Social Security (Contributions) Regulations 2001 reg. 10.
* SSCBA s. 9 (2): "the secondary percentage is [15%]"
* reg. 10 (d): "the secondary threshold (for secondary Class 1 contributions) shall be [£96]" a week: 52 × £96 = £4 992 a year for evenly paid weekly earnings
-/

namespace UkGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Secondary Class 1 NICs", sched := Schedule.ofList [(0, 0), (4992, 1500)], ceiling := -1 }

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "SSCBA 1992 s. 9 (2): secondary percentage 15%; SI 2001/1004 reg. 10 (d): secondary threshold £96 a week")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      charge o c.name a.wages id
        -- f29 correction (2026-11-26): the under-21 zero rate (SSCBA 1992 s. 9A) is standing law; 2026-27 figures from
        -- https://www.gov.uk/guidance/rates-and-thresholds-for-employers-2026-to-2027 (fetched 2026-11-26): "Upper secondary
        -- threshold (under 21) £967 per week £4,189 per month £50,270 per year", secondary threshold £96 per week, 15 %.
        -- The weekly figure x 52 is kept, as for 2025 and for the secondary threshold of `c0`.
        (fun x => if (g.year == 2025 || g.year == 2026) && a.age < 21 then divR .down (1500 * pos (x - 52 * 967)) BP else c.amount x)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
        (statute := if g.year == 2026 && a.age < 21 then "SSCBA 1992 s. 9A (3), (7)-(9): under-21 zero rate to the upper secondary threshold; HMRC 2026-27: £967 a week (£50,270 a year), then 15 %; https://www.gov.uk/guidance/rates-and-thresholds-for-employers-2026-to-2027" else if g.year == 2025 && a.age < 21 then "SSCBA1992 s.9A(3),(7)-(9): under21 zero rate to upper secondary threshold; HMRC2025-26 weekly967, then15%; https://www.legislation.gov.uk/ukpga/1992/4/section/9A ; https://www.gov.uk/guidance/rates-and-thresholds-for-employers-2025-to-2026" else st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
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
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer, .payroll],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g ++ levyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["UK 2200/3000: legislation.gov.uk 2025-07-01"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household then [if g.year == 2025 then "employment allowance and apprentice zero rates not modelled; annual thresholds taken as52weeks; under21 age held constant for the whole tax year, changes of contribution category during the year not represented" else "employment allowance, under-21 and apprentice zero rates not modelled; annual threshold taken as 52 weeks"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

  ++ (if g.year == 2025 && g.entity == .company && g.company.payroll > 0 then ["Apprenticeship Levy: payroll is assumed to be the full annual Class1 earnings bill. Standalone employer with full15000 allowance unless apprenticeshipLevyNoAllowance declares zero allocation; intermediate connected-company allocations and statutory s.103 entitlement determinations not represented."] else [])

#guard c0.amount 4000 == 0
#guard c0.amount 50000 == 6751

#guard apprenticeshipLevy 3000000 15000 == 0
#guard apprenticeshipLevy 4000000 15000 == 5000
#guard apprenticeshipLevy 1000000 0 == 5000

end UkGlobal.Social
