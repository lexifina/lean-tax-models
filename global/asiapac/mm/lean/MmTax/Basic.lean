import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Myanmar: income tax on salary, fiscal year 2025-26 (1 April 2025 - 31 March 2026)

Access tier B. Global law's Myanmar corpus holds the Constitution and three other acts, not the Income Tax Law (1974)
nor the yearly Union Tax Law; mlis.gov.mm did not answer. The amounts below are the Internal Revenue Department's own
page "တစ်ဦးချင်းပုဂ္ဂိုလ်" (individuals, https://www.ird.gov.mm/tax-knowledge/taxes/individual, saved as
`mm/law/ird_ind.html` 2026-11-20; official secondary), which cites the provisions:
* Union Tax Law 2025 s. 19 (က): salary income up to 4,800,000 kyat a year ("လစာဝင်ငွေ (၄၈) သိန်းထိ") is exempt.
* s. 19 (ဂ): above that, the total income less the Income Tax Law s. 6 reliefs is taxed by bands: 1-2,000,000 0 %;
  2,000,001-10,000,000 5 %; 10,000,001-30,000,000 10 %; 30,000,001-50,000,000 15 %; 50,000,001-70,000,000 20 %;
  70,000,001 and above 25 %.
* Income Tax Law s. 6 reliefs: basic relief 20 % of total income, at most 10,000,000 ("စုစုပေါင်းဝင်ငွေ၏ ၂၀ ရာခိုင်နှုန်း၊
  ကျပ်သိန်း ၁၀၀ ထက်မပိုစေရ"); a parent living with the taxpayer 1,000,000 each; one spouse 1,000,000; each child
  500,000; life insurance premiums; social security contributions (taxpayer only). Non-resident foreigners get none
  (Union Tax Law 2025 s. 24).
* Rent: commercial tax 5 % above 50,000,000 a year (s. 14 (င), exempt to 50,000,000, s. 15 (ခ)) and income tax 10 % on
  rent less the s. 6 reliefs; capital gains 10 % (s. 27 (ခ)), exempt if total sales in the year do not exceed
  10,000,000 (s. 28).
Not reached: the Social Security Law contribution rate and ceiling (employee contributions `unsupported`).
Unit: individual. Year: fiscal 2025-26 (the Union Tax Law 2025 year).
-/

namespace MmTax
open TaxKernel

def sched : Schedule := Schedule.ofList [(0, 0), (2000000, 500), (10000000, 1000), (30000000, 1500),
  (50000000, 2000), (70000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def salaryExempt : Int := 4800000
def basicRelief (total : Int) : Int := min (divR .down (2000 * pos total) BP) 10000000
def spouseRelief : Int := 1000000
def childRelief : Int := 500000

/-- UTL 2025/2026 s. 19(a): “လစာမှ နှစ်တစ်နှစ်အတွင်း ဝင်ငွေကျပ်ငွေ ၄၈ သိန်းအထိ”
(MMK 4,800,000 annual salary per individual); s. 19(b)-(c) taxes salary above that limit.
Original official PDFs: owners/MM/utl2025_burmese.pdf (6/2025, effective 2025-04-01,
SHA256 5be17ba4b4fdeede41c2a8f1110ae415921f9ef406d1026f012ee1ecb373289c),
y2026/research/src/mm/r4/utl2026.pdf (18/2026, effective 2026-04-01,
SHA256 7633e46e26dc6d59147ccbe3264d6a8ff40908b524ee0160f4d6df2af35c29d3).
URLs and publication dates: owners/MM/SOURCES.md. -/
def salaryTax (salary : Int) (spouse : Bool) (kids : Nat) : Int × Int :=
  if salary ≤ salaryExempt then (0, 0) else
  let ti := pos (salary - basicRelief salary - (if spouse then spouseRelief else 0) - childRelief * kids)
  (sched.tax Rule.unitDown ti, ti)

/-- Union Taxation Laws 2025 and 2026 ss. 19(c), 20; Income Tax Law ss. 8, 10-11, 14A.
Canonical selfEmployment is net profit; interest is received income. Only unmarried, childless residents with ordinary business income are computed here;
in multi-adult cases, wages and business must belong to different adults, and household
interest requires a single adult.
Special regimes, further relief and interest expenses are not computed; explicit contrary
facts exclude this path. Sources: global/owners/MM/SOURCES.md and INTEREST_REVIEW.md. -/
def ordinaryBusinessScope (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026)
  && (c.adults.all (fun a => a.selfEmployment == 0) || !(c.bool? "mmSpecialBusinessTreatment" |>.getD false))
  && !(c.bool? "mmAdditionalIncomeRelief" |>.getD false)
  && (c.interest == 0 || (!(c.bool? "mmInterestSpecialTreatment" |>.getD false)
    && !(c.bool? "mmInterestExpensesPresent" |>.getD false)
    && (c.int? "investmentLoanInterest" |>.getD 0) == 0))
  && !c.married && c.children.isEmpty && !c.adults.isEmpty
  && (c.interest == 0 || c.adults.length == 1)
  && (c.adults.all fun a => a.wages >= 0 && a.pension == 0 && a.selfEmployment >= 0
      && (a.wages == 0 || (c.adults.length > 1 && a.selfEmployment == 0)))
  && c.interest >= 0 && (c.interest > 0 || c.adults.any (fun a => a.selfEmployment > 0))
  && c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0
  && c.charitable == 0 && c.pensionContributions == 0
  && (c.bool? "taxResident" |>.getD true)
  && (match c.raw.getObjValAs? (Array Lean.Json) "adults" with
      | .ok adults => adults.all fun a => (a.getObjValAs? Bool "taxResident").toOption.getD true
      | .error _ => false)

/-- ITL s. 8(b): salary is assessed separately from professional/business income.
Only the uncapped basic-relief case with no stated exceptional facts is computed.
Sources and remaining limitations: global/owners/MM/MIXED_INCOME_REVIEW.md. -/
def mixedBusinessScope (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026)
  && !(c.bool? "mmSpecialBusinessTreatment" |>.getD false)
  && !(c.bool? "mmAdditionalIncomeRelief" |>.getD false)
  && !c.married && c.children.isEmpty && c.adults.length == 1
  && (c.adults.all fun a => a.wages > salaryExempt && a.selfEmployment > 0
      && a.wages + a.selfEmployment <= 50000000 && a.pension == 0)
  && c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0
  && c.charitable == 0 && c.pensionContributions == 0
  && (c.bool? "taxResident" |>.getD true)
  && (match c.raw.getObjValAs? (Array Lean.Json) "adults" with
      | .ok adults => adults.all fun a => (a.getObjValAs? Bool "taxResident").toOption.getD true
      | .error _ => false)

/-- An explicitly non-resident adult is not calculated on the resident schedule.
Other adult residence defaults to resident if not stated; household false affects both. -/
def adultNonresident (c : HouseholdLine) (i : Nat) : Bool :=
  (c.bool? "taxResident" == some false) ||
  (match c.raw.getObjValAs? (Array Lean.Json) "adults" with
   | .ok adults =>
     match adults[i]? with
     | some a => (a.getObjValAs? Bool "taxResident").toOption == some false ||
                 (a.getObjValAs? Bool "resident").toOption == some false
     | none => false
   | .error _ => false)

/-- Partial salary result for two unmarried adults without dependants or other income.
The non-resident adult's income tax is uncomputed. ITL s. 4(b), UTL ss. 19 and 24;
conditions and sources: global/owners/MM/NONRESIDENT_SALARY_REVIEW.md. -/
def twoAdultNonresidentSalary (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) && c.adults.length == 2
  && !c.married && c.children.isEmpty
  && (c.adults.all fun a => a.wages >= 0 && a.selfEmployment == 0 && a.pension == 0)
  && (c.adults.any fun a => a.wages > 0)
  && c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0
  && c.charitable == 0 && c.pensionContributions == 0
  && (adultNonresident c 0 || adultNonresident c 1)

/-- 2026-11-30: Union Taxation Law 2025 s. 24(b) (official English text held, `mm/law/mm_utl2025.pdf`; the 2024 Law has
the same words): "If a foreigner is a non-resident, the reliefs under sections 6 and 6A of the Income Tax Law shall not be
deducted. In the case of income under the salary head, the income tax shall be levied on total income at the tax rates in
subsection (c) of section 19 of this Law." One explicitly non-resident adult whose `nationality` is stated and is not
Myanmar, salary only: the s. 19(c) scale (`sched`) on the whole salary, no exemption or relief. Key 2026 only (the 2026 Law
is held in Burmese; this section not re-read there). Without a stated nationality the household stays uncomputed. -/
def adultNationality (c : HouseholdLine) : String :=
  let a : Lean.Json := match c.raw.getObjValAs? (Array Lean.Json) "adults" with
    | .ok adults => adults[0]?.getD Lean.Json.null
    | .error _ => Lean.Json.null
  let s : String := ((a.getObjValAs? String "nationality").toOption.getD "").trimAscii.toString.toUpper
  if s.isEmpty then ((c.str? "nationality").getD "").trimAscii.toString.toUpper else s

def nonresidentForeignSalary (c : HouseholdLine) : Bool :=
  c.year == 2026 && c.adults.length == 1 && adultNonresident c 0
  && (c.adults.all fun a => a.wages > 0 && a.selfEmployment == 0 && a.pension == 0)
  && c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0
  && !(adultNationality c).isEmpty && !(["MM", "MMR", "MYANMAR"].contains (adultNationality c))

/-- Do not apply the resident calculation to a single explicitly non-resident adult.
Nationality, income source, treaty and exemption treatment require separate assessment.
See global/owners/MM/NONRESIDENT_SALARY_REVIEW.md. -/
def nonresidentIncomeScope (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) && c.adults.length == 1 && !nonresidentForeignSalary c
  && ((c.adults.any fun a => a.wages != 0 || a.selfEmployment != 0 || a.pension != 0)
      || c.interest != 0 || c.dividends != 0 || c.capitalGains != 0 || c.rentalIncome != 0)
  && ((c.bool? "taxResident" == some false) ||
      (match c.raw.getObjValAs? (Array Lean.Json) "adults" with
      | .ok adults => adults.any fun a =>
          (a.getObjValAs? Bool "taxResident").toOption == some false ||
          (a.getObjValAs? Bool "resident").toOption == some false
      | .error _ => false))

/-- The remaining households with an explicitly non-resident adult need income-source,
nationality and family-relief allocation before an overall income tax can be reported.
The simple two-adult salary-only case is handled as a partial result separately. -/
def nonresidentUncomputed (c : HouseholdLine) : Bool :=
  nonresidentIncomeScope c ||
  ((c.year == 2025 || c.year == 2026) && c.adults.length == 2
   && !twoAdultNonresidentSalary c
   && ((c.adults.any fun a => a.wages != 0 || a.selfEmployment != 0 || a.pension != 0)
       || c.interest != 0 || c.dividends != 0 || c.capitalGains != 0 || c.rentalIncome != 0)
   && (adultNonresident c 0 || adultNonresident c 1))

def ordinaryBusinessTax (net : Int) : Int × Int :=
  let ti := pos (net - basicRelief net)
  (sched.tax Rule.unitDown ti, ti)

def out (c : HouseholdLine) : Out :=
  let idx := List.range c.adults.length
  let sal (a : Adult) : Int := pos a.wages
  let top : Nat := match c.adults with
    | [a0, a1] => if sal a1 > sal a0 then 1 else 0
    | _ => 0
  let rs := (c.adults.zip idx).map fun (a, i) =>
    let others : List (Adult × Nat) := (c.adults.zip idx).filter (fun p => p.2 ≠ i)
    let sp := c.married ∧ c.isCouple ∧ i = top ∧ others.all (fun p => sal p.1 ≤ 0)
    if nonresidentForeignSalary c then (sched.tax Rule.unitDown (sal a), sal a)
    else if nonresidentUncomputed c then (0, 0)
    else if twoAdultNonresidentSalary c then
      if adultNonresident c i then (0, 0) else salaryTax (sal a) false 0
    else if ordinaryBusinessScope c then
      if a.wages > 0 then salaryTax (sal a) false 0
      else ordinaryBusinessTax (a.selfEmployment + c.interest)
    else if mixedBusinessScope c then
      let salary := salaryTax (sal a) false 0
      let business := ordinaryBusinessTax a.selfEmployment
      (salary.1 + business.1, salary.2 + business.2)
    else salaryTax (sal a) sp (if i = top then c.childrenUnder 18 else 0)
  Out.make c "MM" "MMK" (sumInts (rs.map (·.1)))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2))),
      -- UTL 2025/2026 s. 19(a): annual salary exemption per person, not per household.
      Out.d "exemptSalaryIncome" (if nonresidentUncomputed c then 0 else
        sumInts ((c.adults.zip idx).map fun (a, i) =>
          if adultNonresident c i || sal a > salaryExempt then 0 else sal a)),
      Out.dStr "note" (if nonresidentForeignSalary c then "non-resident foreigner's salary: UTL s. 24(b), s. 19(c) rates on the whole salary, no reliefs"
        else if nonresidentUncomputed c then "household income tax not computed for non-resident facts"
        else if twoAdultNonresidentSalary c then "partial salary tax: explicit non-resident adult uncomputed; other adult assumed resident unless stated"
        else if ordinaryBusinessScope c then
        (if c.adults.any (fun a => a.wages > 0) then
           "salary and ordinary net business assessed separately for each adult; ITL s. 4(b), UTL 2025/2026 ss. 19, 20"
         else if c.interest == 0 then "ordinary resident net business income only; UTL 2025/2026 ss. 19(c), 20"
         else "ordinary resident business and interest income; UTL 2025/2026 ss. 19(c), 20")
        else if mixedBusinessScope c then
          "salary and ordinary net business assessed separately; ITL s. 8(b), UTL 2025/2026 ss. 19, 20"
        else "child and spouse reliefs claimed by the higher earner; children under 18 counted (reading)")])
    (unsupported := (if nonresidentUncomputed c then
        ["household income tax not computed: non-resident source, nationality, relief and treaty treatment require assessment"] else []) ++
      (if twoAdultNonresidentSalary c then
        ["partial household income tax: non-resident salary not computed; other adults assumed resident unless stated"] else []) ++
      (if c.adults.any (fun a => a.wages > 0) then
        [if nonresidentUncomputed c then "employee social security contributions not modelled"
         else "employee social security contributions and their s. 6 relief: Social Security Law rates not reached"] else []) ++
      (if c.rentalIncome ≠ 0 then ["rent: separate 10 % income tax after reliefs and 5 % commercial tax above 50,000,000 not modelled"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains 10 % (s. 27) with the 10,000,000 sales exemption (s. 28): needs sale proceeds"] else []) ++
      (if c.dividends != 0 || (c.interest != 0 && (!ordinaryBusinessScope c || nonresidentUncomputed c)) then ["interest and dividends: treatment not on the IRD page"] else []) ++
      (if c.adults.any (fun a => a.selfEmployment ≠ 0) && !ordinaryBusinessScope c && !mixedBusinessScope c then ["self-employment (profession/business) income not modelled"] else []) ++
      (if !nonresidentUncomputed c && (ordinaryBusinessScope c || mixedBusinessScope c) then ["special regimes and additional relief for business income not modelled; ordinary treatment assumed"] else []) ++
      (if c.interest != 0 && ordinaryBusinessScope c && !nonresidentUncomputed c then ["interest: special treatment, income expenses and foreign credits not modelled; ordinary treatment assumed"] else []) ++
      (if c.adults.any (fun a => a.pension ≠ 0) then ["pensions not modelled"] else []))

def country : Country := { code := "MM", name := "Myanmar (FY 2025-26)", currency := "MMK", year := "2025", compute := out }

/-- Social Security Law 2012 (Pyidaungsu Hluttaw Law No. 15/2012, effective 1 April 2014) ss. 11(a), 15(a), 17, 18;
Social Security Rules (Ministry of Labour Notification No. 41/2014) Rules 54(a), 55(a)(i)
("two per cent by the employer and two per cent by the worker, totally four per cent"), 56(a).
Official wage ceiling MMK 300,000/month = MMK 3,600,000/year; worker cap MMK 6,000/month = MMK 72,000/year
(MOL post mol.gov.mm/?p=38850, 2024-01-03: "အများဆုံးလုပ်ခလစာ (၃)သိန်း အထိ သတ်မှတ်ထားပြီး အလုပ်သမားထည့်ဝင်ကြေး ၂ % အတွက် ၆,၀၀၀ ကျပ်";
active in FY 2026-27 per MOL aggregate receipts, no ceiling revision published).
Conditions: establishment with >= 5 workers in covered townships (not an input; assumed covered for resident wage earners);
initial registration age <= 60 (not an input; standard 2 % rate applied); ITL s. 6(c)(2)(dd) PIT deduction not modelled. -/
def employeeSsb (wages : Int) : Int :=
  divR .down (200 * min (pos wages) 3600000) BP

def out26 (c : HouseholdLine) : Out :=
  let base := out c
  let idx := List.range c.adults.length
  let empSsb : Int :=
    if nonresidentUncomputed c then 0
    else sumInts ((c.adults.zip idx).map fun (a, i) =>
      if adultNonresident c i then 0 else employeeSsb a.wages)
  let hasCoveredWage : Bool :=
    !nonresidentUncomputed c && (c.adults.zip idx).any fun (a, i) => a.wages > 0 && !adultNonresident c i
  let unsup :=
    base.unsupported.map fun s =>
      if s == "employee social security contributions and their s. 6 relief: Social Security Law rates not reached" then
        if hasCoveredWage then
          "employee social security: standard 2 % (max MMK 6,000/month) modelled for establishments with >= 5 workers in covered townships and initial registration age <= 60; ITL s. 6(c)(2)(dd) PIT deduction not modelled"
        else
          "employee social security contributions not modelled"
      else s
  { base with employeeSocial := empSsb, unsupported := unsup }

def country26 : Country :=
  { code := "MM", name := "Myanmar (FY 2026-27)", currency := "MMK", year := "2026",
    compute := out26, computeWith := fun _ c => out26 c }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (country26.computeWith [] { id := "t", adults := [{ age := 40, wages := 2400000 }] }).employeeSocial = 48000
#guard (country26.computeWith [] { id := "t", adults := [{ age := 40, wages := 4800000 }] }).employeeSocial = 72000
#guard (country.computeWith [] { id := "t", adults := [{ age := 40, wages := 4800000 }] }).employeeSocial = 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employeeSsb 2400000 = 48000
#guard employeeSsb 3600000 = 72000
#guard employeeSsb 4800000 = 72000
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The s. 19 (က) exemption is all-or-nothing: one kyat of salary above 4,800,000 brings tax on everything above the
   reliefs and the zero band (a notch of 92,000 kyat for a single person). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (salaryTax 4800000 false 0).1 = 0
#guard (salaryTax 4800001 false 0).1 = 92000

end MmTax
