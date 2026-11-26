import Lean

/-!
Country-owned staging module: EIT Law article 28; Implementing Regulations article 93;
Guo Ke Fa Huo [2016] 32 article 11(4)-(6).
Official text: https://www.gov.cn/gongbao/content/2016/content_5076985.htm

This module evaluates necessary numeric conditions only. It does not establish
administrative recognition, IP ownership, field classification, innovation assessment,
registration duration, residence, incident history, or continuing certificate validity.
The shared validator and the country tax projection are not installed by this file.
Amounts are whole CNY; exact cross-products preserve threshold inclusivity.
-/
namespace CnQualification

inductive Decision where
  | accepted | rejected | unknown
  deriving BEq, Repr

/-- Rejection of one necessary condition takes precedence over missing evidence. -/
def conjunction (xs : List Decision) : Decision :=
  if xs.contains .rejected then .rejected
  else if xs.contains .unknown then .unknown
  else .accepted

structure Period where
  year : Nat
  salesRevenue : Int
  totalIncome : Int
  qualifyingIncome : Int
  researchExpense : Int
  domesticResearchExpense : Int
  staffCount : Int
  researchStaffCount : Int
  deriving Repr

/-- Schema-level admissibility; a negative amount or impossible component is invalid. -/
def validPeriod (p : Period) : Bool :=
  [p.salesRevenue, p.totalIncome, p.qualifyingIncome, p.researchExpense,
   p.domesticResearchExpense, p.staffCount, p.researchStaffCount].all (fun x => decide (0 ≤ x)) &&
  decide (p.domesticResearchExpense ≤ p.researchExpense) &&
  decide (p.qualifyingIncome ≤ p.totalIncome) &&
  decide (p.researchStaffCount ≤ p.staffCount)

/-- Article 11(5): the most recent accounting year's sales select the rate. -/
def researchRateBp (latestSales : Int) : Int :=
  if latestSales ≤ 50000000 then 500
  else if latestSales ≤ 200000000 then 400
  else 300

/-- No fictitious passing ratio when the required denominator is zero. -/
def ratioAtLeast (numerator denominator rateBp : Int) : Decision :=
  if numerator < 0 || denominator < 0 then .rejected
  else if denominator == 0 then .unknown
  else if numerator * 10000 ≥ denominator * rateBp then .accepted
  else .rejected

structure NumericResult where
  valid : Bool
  completeWindow : Bool
  researchStaff : Decision
  researchIntensity : Decision
  domesticResearch : Decision
  qualifyingIncome : Decision
  deriving Repr

def NumericResult.decision (r : NumericResult) : Decision :=
  if !r.valid then .unknown
  else conjunction [r.researchStaff, r.researchIntensity, r.domesticResearch, r.qualifyingIncome]

/--
Input periods are chronological and contain the last one, two or three completed
accounting years of the actual operating period. `requiredYears` is determined by
the country date/evidence adapter, never by a requested tax result. Missing years
remain unknown; duplicate, excess or out-of-order years invalidate the shape.
Annual staff and income ratios use the last supplied period only when it is the
required last accounting year. Incomplete historical research facts remain unknown.
-/
def assessNumeric (lastYear requiredYears : Nat) (periods : List Period) : NumericResult := Id.run do
  let years := periods.map (·.year)
  let validCount := 1 ≤ requiredYears && requiredYears ≤ 3
  let expected := (List.range requiredYears).map (fun i => lastYear + 1 - requiredYears + i)
  let validYears := years.eraseDups.length == years.length &&
    years.all (fun y => expected.contains y) && years == years.mergeSort (· ≤ ·)
  let valid := validCount && decide (requiredYears ≤ lastYear + 1) &&
    periods.all validPeriod && validYears
  let complete := valid && years == expected
  let latest := periods.find? (fun p => p.year == lastYear)
  let staff := match latest with
    | none => Decision.unknown
    | some p => ratioAtLeast p.researchStaffCount p.staffCount 1000
  let income := match latest with
    | none => Decision.unknown
    | some p => ratioAtLeast p.qualifyingIncome p.totalIncome 6000
  let sales := periods.foldl (fun a p => a + p.salesRevenue) 0
  let research := periods.foldl (fun a p => a + p.researchExpense) 0
  let domestic := periods.foldl (fun a p => a + p.domesticResearchExpense) 0
  let intensity := if !complete then Decision.unknown else
    match latest with
    | none => Decision.unknown
    | some p => ratioAtLeast research sales (researchRateBp p.salesRevenue)
  let domesticShare := if !complete then Decision.unknown else ratioAtLeast domestic research 6000
  return { valid := valid, completeWindow := complete, researchStaff := staff, researchIntensity := intensity, domesticResearch := domesticShare, qualifyingIncome := income }

end CnQualification
