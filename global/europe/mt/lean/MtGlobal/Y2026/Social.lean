import MtGlobal.Social
import TaxKernel.WellFormed

/-! # Malta 2026: 2200 Class 1 employer contribution (reviewer G3, 2026-11-23)

Research mt 12 (reviewer RX / RW1, A): employer 10 % of the basic weekly wage, a fixed EUR 55.93 a week from a basic weekly wage of EUR 559.31 (born from 1.1.1962), 2025: EUR 54.43 from 544.29.
Ordinary household employees: Cap.318 art.7(2)(a), Tenth Schedule Part I; EC TEDB 429, 1 Jan 2026, A “0.10 229.44 6.62”, B “0.10 229.44 22.94”, C “10%”, D “49.04” / “55.93” for the pre-1962 / later birth cohorts. Birthday-year weeks and individual payroll composition are unresolved. -/

namespace MtGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def c26 : Contribution := { MtGlobal.Social.gxc0 with ceiling := 29084 }

-- provenance: property (well-formedness of the parameter record)
theorem c26_valid : TaxKernel.Contribution.wf c26 = true := by decide

def st26 : String := "Social Security Act (Cap. 318) Class 1: employer 10 % of the basic weekly wage, at most 55.93 EUR a week from 1.1.2026 (band ceiling 559.30 EUR a week; born from 1.1.1962): 2 908 EUR a year (research mt 12; Social Security Department 2026 table)"

def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (adult, index) => 0 < adult.wages &&
    !MtTax.classOneWeekBasisMissing 2026 g.household adult index)).map fun (a, i) =>
    MtGlobal.Social.employerHouseholdCharge 2026 g.household a i c26 st26

def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  [charge .sscEmployer c26.name g.company.payroll id (fun _ => n * c26.amount avg) (event := "payroll") (level := .social) (statute := st26)]

def family26 : Family :=
  { name := "2200 employer contributions (gap pass)", covers := [.sscEmployer], run := fun _ g _ => householdCharges g ++ companyCharges g }

def notes26 (g : CanonGlobal) : List String :=
  if g.entity != .company && MtTax.classOneUnassessedAdults 2026 g.household > 0 then [MtTax.classOneMissingNotice]
  else if g.entity != .company && g.household.adults.zipIdx.any (fun (adult, index) => (MtTax.soleJobPayroll? 2026 g.household adult index).isSome) then
    ["MT 2200: supplied complete sole-job payrolls use actual insurable weeks and weekly basic pay; other workers retain the annual estimates and student categories are not determined."]
  else if g.entity != .company && g.household.adults.zipIdx.any (fun (_, index) => MtTax.soleJobBelowEight 2026 g.household index) then
    ["MT 2200: mandatory Class One excludes each stated sole job of less than eight hours in every calendar week. Other jobs and varying schedules are not determined."]
  else if g.entity != .company && g.household.adults.any (fun adult => adult.age ≥ 16 && adult.age < 65 && MtTax.weeklyCents adult.wages ≥ 10) then
    ["MT 2200: ordinary household employees use the employer weekly rate by category and birth cohort. Partial years, post-65 status and special student rates are unresolved."]
  else if g.entity != .company && g.household.adults.any (fun adult => 0 < adult.wages) &&
      g.household.adults.all (fun adult => adult.wages ≤ 0 || adult.age < 16) then
    ["MT 2200: no compulsory Class One contribution before age sixteen (Cap.318 art.3(1))."]
  else if (g.entity == .company && g.company.payroll > 0) || g.household.adults.any (fun a => 0 < a.wages) then
    ["MT 2200 (2026): Class 1 employer 10 % to 559.30 EUR a week read as 52 weeks of the annual wages; the weekly minimum contribution and the lower ceiling of persons born before 1.1.1962 are not applied; company payroll spread over its employees"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c26.amount 20000 == 2000
#guard c26.amount 29084 == 2908
#guard c26.amount 60000 == 2908
#guard c26.amount 60000 > MtGlobal.Social.gxc0.amount 60000

-- provenance: statute (law/tedb_ssc_employees_428_20260101_generalComments.json, sha256 6891bc9651d9d846, EC TEDB 428 situation 1.1.2026, "SSC 'Employed' (Class1) Rates in 2026": A "0.10 229.44 6.62", B "0.10 229.44 22.94", C "10%", D "49.04**" / "55.93***"; Cap.318 art.7(2)(a) Tenth Schedule Part I; in force 2026)
theorem anchor_MtTax_ss2026Class1 : MtTax.ss2026Class1.lowWage = 22944 ∧ MtTax.ss2026Class1.catA = 662 ∧
    MtTax.ss2026Class1.catB = 2294 ∧ MtTax.ss2026Class1.maxOld = 4904 ∧ MtTax.ss2026Class1.maxNew = 5593 := by decide
/- Exact values, employee Class One 2026 (cents a week) from the same table. Weekly wage = annual*100/52 rounded:
1 → 0.0 ≤ 229.44: B 22.94 (age 40) / A 6.62 (age 17). 11931 → 1193100/52 = 22944.23 → 22944 ≤ 22944: B 2294.
11932 → 22946.15 → 22946 > 22944: C 10 % = 2294.6 → 2295. 60000 → 115384.6 → 115385, 10 % = 11538.5 > D 55.93 → 5593;
age 64 in 2026 = born 1962 ("born on or from 1st January 1962") → 5593. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard MtTax.class1WeeklyY 2026 40 1 == 2294
#guard MtTax.class1WeeklyY 2026 17 1 == 662
#guard MtTax.class1WeeklyY 2026 40 11931 == 2294
#guard MtTax.class1WeeklyY 2026 40 11932 == 2295
#guard MtTax.class1WeeklyY 2026 40 60000 == 5593
#guard MtTax.class1WeeklyY 2026 64 60000 == 5593
-- provenance: statute (same TEDB 428 2026 table, employer share equal to the employee D cap: 55.93 EUR a week * 52 = 2908.36 EUR a year; 10 % of a 100000 EUR wage = 10000 > 2908.36 → 2908 whole EUR)
#guard c26.amount 100000 == 2908
#guard c26.amount 23457 == 2345

end MtGlobal.Y2026.Social
