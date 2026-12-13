import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Thailand: personal income tax, tax year 2025 (B.E. 2568)

Access tier A for the income tax (Revenue Code as published by the Revenue Department, rd.go.th, pages saved in
`th/law/`, fetched 2026-11-20; sha256 in `SHA256SUMS`). Provisions used (Thai text quoted):
* s. 42 bis (rd_5937): income under s. 40 (1) and (2) "ยอมให้หักค่าใช้จ่ายเป็นการเหมาได้ร้อยละ 50 แต่รวมกันต้องไม่เกิน
  100,000 บาท" (Revenue Code Amendment Act No. 44, B.E. 2560); each spouse deducts separately.
* s. 47 (1): (ก) taxpayer 60,000; (ข) spouse 60,000; (ค) (1) legitimate child "คนละ 30,000 บาท" and for the second and
  later child "ที่เกิดในหรือหลังปี พ.ศ. 2561 ให้หักลดหย่อนได้เพิ่มอีกคนละ 30,000 บาท" (Act No. 46, B.E. 2561); children
  counted only if minors or at most 25 in higher education with income under 30,000; (ฌ) social security contributions
  as paid. s. 47 (2): where both spouses have income, (ก) and (ข) together 120,000 (so the spouse allowance only counts
  for a spouse without income).
* s. 48 (1) + "บัญชีอัตราภาษีเงินได้" (rd_5938, Act No. 44, B.E. 2560): net income to 300,000 5 %; 300,000-500,000 10 %;
  500,000-750,000 15 %; 750,000-1,000,000 20 %; 1,000,000-2,000,000 25 %; 2,000,000-5,000,000 30 %; above 35 %.
* Royal Decree No. 470 (B.E. 2551) s. 4 (rd_37669): net income "เฉพาะส่วนที่ไม่เกินหนึ่งแสนห้าหมื่นบาทแรก" is exempt.
* s. 48 (2): with assessable income of 120,000 or more (not counting s. 40 (1) income) tax is not less than 0.5 % of that
  income. Royal Decree No. 480 (B.E. 2552) s. 3 (law/rd_40923_rd480.html, law/dc480.pdf; read 2026-11-20 by L1-S):
  "ให้ยกเว้นภาษีเงินได้ ... สำหรับภาษีที่ต้องเสียตามมาตรา 48(2) เฉพาะกรณีผู้มีเงินได้มีภาษีที่ต้องเสียทั้งสิ้นจำนวนไม่เกินห้าพันบาท
  ในปีภาษีนั้น" (the s. 48 (2) tax is exempt when it is 5,000 baht or less; the s. 48 (1) tax stays due). So the 0.5 % floor
  applies only when it exceeds 5,000, i.e. above 1,000,000 of such income. s. 48 (3) (ก): bank and bond interest may be taxed separately at 15 % (the taxpayer's election; the cheaper of
  inclusion and 15 % is taken).
Not reached: the ministerial regulations fixing the social security rate and wage base (sso.go.th lists them but its
download links answer 404 to scripts), so employee social security and its s. 47 (1) (ฌ) deduction are `unsupported`.
W5 pattern A (2026-11-20): employee social security (s. 33 insured) added, input `"w5Contrib": false` drops it and
restores the earlier outputs. Ministerial regulations from the SSO's own copies (an archived copy captures of 2021-06-21 of
sso.go.th files_storage PDFs; the live download links answer 404), read from the page images; files in `th/law/w5/`:
* กฎกระทรวงกำหนดอัตราเงินสมทบกองทุนประกันสังคม พ.ศ. 2545 (R.G. 119/125 ก, 27 Dec 2002) ข้อ 2 (2), บัญชี ข: insured
  1.5 % (injury, sickness, invalidity, death, maternity) from 1 Jan 2004; ข้อ 3, บัญชี ค: insured 3 % (child allowance,
  old age).
* กฎกระทรวงกำหนดอัตราเงินสมทบ...ในกรณีว่างงาน พ.ศ. 2546 (R.G. 120/129 ก, 31 Dec 2003) ข้อ 1 (3): insured 0.5 %.
  Total 5 % of wages.
* กฎกระทรวง ฉบับที่ 7 (พ.ศ. 2538) (R.G. 112/13 ก, 30 Mar 1995) ข้อ 1: wage base "ไม่ต่ำกว่าเดือนละหนึ่งพันหกร้อย
  ห้าสิบบาท และไม่เกินเดือนละหนึ่งหมื่นห้าพันบาท" (1,650 to 15,000 a month); in force through 2025 (repealed from
  1 Jan 2026 by the กฎกระทรวง of 2568, base 1,650-17,500, listed on sso.go.th).
* Act s. 46 (last paragraph, as amended 1999): fractions of 50 satang or more count as one baht; s. 33: employees aged
  15 to 60, and older employees already insured stay insured (applied to every wage earner aged 15 or more).
* Revenue Code s. 47 (1) (ฌ) (rd_5937): contributions deducted "ตามจำนวนที่จ่ายจริง".
Monthly wage = annual wages / 12; a positive wage below 1,650 a month is assessed on 1,650 (literal). The 2012 rate
regulation (พ.ศ. 2555, archived copy truncated) was not read; the 5 % total of the 2002-2003 regulations is taken as the
rate in force (no 2025 reduction regulation is listed by the SSO).
Unit: spouses file separately (s. 57 ter, joint filing of the wife's income, is marked repealed from tax year 2555);
children's allowance claimed by the higher earner (reading; s. 57 quinquies (2) "คนละกึ่งหนึ่ง" is marked repealed).
-/

namespace ThTax
open TaxKernel

/-- s. 48 (1) schedule with the first 150,000 exempt (Royal Decree 470). -/
def sched : Schedule := Schedule.ofList [(0, 0), (150000, 500), (300000, 1000), (500000, 1500), (750000, 2000),
  (1000000, 2500), (2000000, 3000), (5000000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- s. 48 (2) minimum tax on assessable income other than s. 40 (1) salary (0.5 % from 120,000), exempt by Royal Decree
No. 480 s. 3 when it is not more than 5,000 baht: due only when 0.5 % of that income exceeds 5,000 (income above 1,000,000). -/
def minTax (nonEmp : Int) : Int :=
  if nonEmp ≥ 120000 ∧ 50 * nonEmp > 5000 * BP then divR .down (50 * nonEmp) BP else 0

def expenseDeduction (e : Int) : Int := min (divR .down (5000 * pos e) BP) 100000
def personal : Int := 60000
def spouseAllowance : Int := 60000
def childAllowance : Int := 30000

/-- Revenue Code s. 47(1)(ค)(1): "ที่เกิดในหรือหลังปี พ.ศ. 2561 ... เพิ่มอีกคนละ 30,000 บาท".
The second and later child born in or after 2018 receives the existing supplement: age 7 in 2025, age 8 in 2026.
Year minus age is the model birth-year convention. RD 5937, updated 17-11-2026; owners/TH/FIXES.md.
Birth order counts every represented child before the minor eligibility check:
"ให้นับรวมทั้งบุตรที่ไม่อยู่ในเกณฑ์ได้รับการหักลดหย่อนด้วย" (s.47(1)(ค)).
Section47(1)(ค): "อายุไม่เกินยี่สิบห้าปีและยังศึกษาอยู่ในมหาวิทยาลัยหรือชั้นอุดมศึกษา".
Both2025/2026: the higher-education exception includes age25; income exclusions still apply.
Relationship/maintenance input conditions and other gaps: owners/TH/TH12_SOURCE_REVIEW.md. -/
def childrenAllowance (ages : List Nat) (year : Nat := 2025)
    (deductionExcluded : List Bool := []) (higherEducation : List Bool := [])
    (courtCapacity : List Bool := []) : Int :=
  let facts := (deductionExcluded ++ List.replicate ages.length false).zip
    ((higherEducation ++ List.replicate ages.length false).zip
      (courtCapacity ++ List.replicate ages.length false))
  let ordered := (ages.zip facts).mergeSort (fun a b => a.1 ≥ b.1)
  sumInts ((List.range ordered.length).zip ordered |>.map fun (i, (a, (excluded, (student, court)))) =>
    if (a < 20 || (a ≤ 25 && student) || court) && !excluded then
      childAllowance + (if i ≥ 1 ∧ year ≥ 2018 ∧ a ≤ year - 2018 then childAllowance else 0)
    else 0)

/-- Revenue Code s.47(1)(ค), both2025/2026, RD5937 updated17November2026:
"ตั้งแต่ 30,000 บาทขึ้นไป โดยเงินได้พึงประเมินนั้นไม่เข้าลักษณะตามมาตรา 42".
Supplied annual non-section42 assessable income, before expenses/personal deductions.
Eligibility only; does not add child income. Missing means unassessed. Compare the
decimal exactly so an amount below30000 is not rounded across the eligibility limit.
Source/hash and remaining conditions: owners/TH/FIXES.md TH08. -/
def childIncomeExclusions (c : HouseholdLine) : List Bool :=
  -- OWN4 2026-11-29 (inbox ad989fad_TH_20261129T0429Z_lh24_0). Revenue Code s. 47 (1) (ค), last paragraph, as amended
  -- by Act No. 44 B.E. 2560 (rd.go.th/5937.html, updated 17-11-2026; held exchange/law/TH/
  -- adj39_th_revenue_code_5937.html, sha256 36ca86ae05fded89...): «แต่มิให้หักลดหย่อนสำหรับบุตรดังกล่าวที่มีเงินได้พึงประเมินใน
  -- ปีภาษีที่ล่วงมาแล้วตั้งแต่ 30,000 บาทขึ้นไป โดยเงินได้พึงประเมินนั้นไม่เข้าลักษณะตามมาตรา 42». In force for 2025 and 2026
  -- (both keys call this: ThTax/Basic.lean 2025, ThGlobal/Y2026/Pit.lean 2026). Without the TH figure
  -- thChildNonExemptAssessableIncome, the child's own contract income counts: childInvestmentIncome (s. 40 (4) (a)) and
  -- childEarnings (s. 40 (1)), which this model already charges in full as the child's assessable income
  -- (ThGlobal/HouseholdConcepts.lean). Conditions: 30,000 or more, modelled; not s. 42 income, input (only through
  -- thChildNonExemptAssessableIncome; s. 42 exempt parts of the contract fields are not modelled).
  let micro : Lean.Json → String → Int := fun j k =>
    match j.getObjVal? k with
    | .ok (.num n) => n.mantissa * (10 : Int) ^ 6 / (10 : Int) ^ n.exponent
    | _ => 0
  (TaxKernel.K.«children».arr c.raw).toList.map fun j =>
    match j.getObjVal? TaxKernel.K.«thChildNonExemptAssessableIncome».name with
    | .ok (.num n) => decide (n.mantissa ≥ 30000 * (10 : Int) ^ n.exponent)
    | _ => decide (micro j "childInvestmentIncome" + micro j "childEarnings" ≥ 30000 * (10 : Int) ^ 6)

/- Section47(1)(ค), both2025/2026, RD5937 updated17November2026.
Qualifying supported legitimate child still in university/higher education this year;
exception input contract: owners/TH/TH12_SOURCE_REVIEW.md. Age/income checked separately. -/
def childHigherEducation (c : HouseholdLine) : List Bool :=
  (TaxKernel.K.«children».arr c.raw).toList.map (fun j => TaxKernel.K.«thChildHigherEducation».bool j)

/- Section47(1)(ค): "ศาลสั่งให้เป็นคนไร้ความสามารถหรือเสมือนไร้ความสามารถอันอยู่ในความอุปการะเลี้ยงดู".
Both2025/2026, RD5937 updated17November2026; no age ceiling in this alternative.
Qualifying child/order/maintenance facts: owners/TH/TH13_SOURCE_REVIEW.md. -/
def childCourtCapacity (c : HouseholdLine) : List Bool :=
  (TaxKernel.K.«children».arr c.raw).toList.map fun j =>
    ["incapable", "quasiIncapable"].contains
      ((j.getObjVal? TaxKernel.K.«thChildCourtCapacityStatus».name).toOption.bind (fun v => v.getStr?.toOption) |>.getD "")

/- RevenueCode47(1)(ค): "ให้นับเฉพาะบุตรที่มีชีวิตอยู่"; the allowance is full-year
when eligibility existed during the year. Birth order separately includes deceased children.
Both2025/2026, official RD5937 updated17November2026. Exact positive Gregorian death year;
child age remains age in the selected year, not age at death. owners/TH/TH18_SOURCE_REVIEW.md. -/
def childDeductionExclusions (c : HouseholdLine) (year : Nat) : List Bool :=
  let priorDeath := (TaxKernel.K.«children».arr c.raw).toList.map fun j =>
    match j.getObjVal? TaxKernel.K.«thChildDeathYear».name with
    | .ok (.num n) =>
        let scale : Int := (10 : Int) ^ n.exponent
        decide (n.mantissa > 0 ∧ n.mantissa % scale = 0 ∧ n.mantissa < Int.ofNat year * scale)
    | _ => false
  ((childIncomeExclusions c).zip priorDeath).map (fun (income, diedBefore) => income || diedBefore)

def progressive (net : Int) : Int := sched.tax Rule.unitDown (pos net)

/- RevenueCode48(3): "ร้อยละ 15.0 ... โดยไม่ต้องนำไปรวมคำนวณภาษีตาม (1) และ (2)".
The separate-interest alternative excludes that interest from both calculations,
while the remaining income still bears its own48(2) minimum. Compute complete
alternatives; Code48(3)(a) requires an election for the separate treatment.
Both2025/2026; official https://www.rd.go.th/5937.html updated17November2026;
Decree480s3 leaves48(1) tax due. Sources/conditions: owners/TH/TH24_SOURCE_REVIEW.md. -/
def incomeTaxWithInterest (net otherNonEmployment intr : Int) (election : Option Bool := none) : Int :=
  let incl := max (progressive (net + intr)) (minTax (pos otherNonEmployment + pos intr))
  let sep := max (progressive net) (minTax (pos otherNonEmployment))
    + divR .down (1500 * pos intr) BP
  -- Code48(3)(a): "ผู้มีเงินได้จะเลือกเสียภาษี ... ก็ได้"; true confirms an eligible election; otherwise inclusion.
  match election with
  | some false => incl
  | some true => sep
  | none => incl

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard incomeTaxWithInterest 0 999999 1000 (some true) = 150
#guard incomeTaxWithInterest 0 1000000 100 (some true) = 15
#guard incomeTaxWithInterest 0 1000001 1000 = 5005
#guard incomeTaxWithInterest 0 1000001 5000000 (some true) = 755000
#guard incomeTaxWithInterest 0 1000001 0 = 5000

/-- W5 pattern A: employee social security, 5 % of the monthly wage within 1,650-15,000 (กฎกระทรวง 2545, 2546;
ฉบับที่ 7 (2538)), rounded to the baht (s. 46: 50 satang and more up), twelve months. -/
def ssMonthly (m : Int) : Int := divR .halfUp (500 * max 1650 (min m 15000)) BP
def socialSecurity (a : Adult) : Int :=
  if a.wages ≤ 0 ∨ a.age < 15 then 0 else 12 * ssMonthly (a.wages / 12)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ssMonthly 15000 = 750 ∧ ssMonthly 100000 = 750 ∧ ssMonthly 1000 = 83 ∧ ssMonthly 10010 = 501

/-- Social Security Act s.4(1)-(3), Act4 B.E.2558: "พระราชบัญญัตินี้ไม่ใช้บังคับแก่".
Final status of every represented employee, not inferred from employer sector.
Held OCS text/current SSO index: owners/TH/FIXES.md TH05; both2025/2026. -/
def section4CategoryExcluded (category : String) : Bool :=
  ["publicPermanent", "studentOwnInstitution", "foreignGovernmentOrInternationalOrganisation"].contains category

def section4Excluded (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) &&
    section4CategoryExcluded ((c.str? "thSsoSection4Category").getD "")

/- Revenue Code40(1): "บำนาญ";42bis: "ร้อยละ 50 แต่รวมกันต้องไม่เกิน 100,000 บาท".
Both2025/2026, official RD5937 updated17November2026; owners/TH/TH10_SOURCE_REVIEW.md.
Optional confirmation: pension is the final non-exempt Thai-assessable40(1) amount,
before expenses/personal deductions; not current-work pay. Ordinary tax does not depend on it.
No exemption, source/treaty or gross-to-assessable calculation is inferred here. -/
def pensionClassified (c : HouseholdLine) (i : Nat) : Bool :=
  boolField (((TaxKernel.K.«adults».arr c.raw)[i]?).getD Lean.Json.null) "thPensionTaxable40_1"

/- Revenue Code42(12),(13),(25), unchanged2025/2026; RD5937 official source.
Final exception category of the whole pension receipt; unknown classes do not exempt.
Source/conditions: owners/TH/TH11_SOURCE_REVIEW.md. -/
def pensionExempt (c : HouseholdLine) (i : Nat) : Bool :=
  ["section42_12", "section42_13", "section42_25"].contains
    (((((TaxKernel.K.«adults».arr c.raw)[i]?).getD Lean.Json.null).getObjVal? TaxKernel.K.«thPensionExemption».name).toOption.bind (fun v => v.getStr?.toOption) |>.getD "")

def pension40_1 (c : HouseholdLine) (a : Adult) (i : Nat) : Int :=
  if pensionExempt c i then 0 else pos a.pension

/- Code40(1),42bis,47(1)(ฌ), both2025/2026; RD5937 updated17November2026:
"เงินสมทบที่ผู้ประกันตนจ่าย ... ตามจำนวนที่จ่ายจริง".
Internal taxable separation amount supplied by the household rule after its exemption.
It shares employment expenses but does not change wages or paid contribution relief.
Official source/hash and conditions: owners/TH/FIXES.md X-4bc4b78e. -/
def separation40_1 (c : HouseholdLine) (i : Nat) : Int :=
  pos (intField (((TaxKernel.K.«adults».arr c.raw)[i]?).getD Lean.Json.null) "thTaxableSeparationPay")

/-- Code47(1)(ช), MR1262(35),(61), DG194 require scheme-specific personal payments.
The existing household amount alone does not compute this relief in either year.
Source/conditions: owners/TH/TH27_SOURCE_REVIEW.md. No monetary rule is changed. -/
def pensionContributionReliefUnsupported (c : HouseholdLine) : List String :=
  if (c.year == 2025 || c.year == 2026) && TaxKernel.K.«pensionContributions».int c.raw != 0 then
    ["1100 grade C: personal pension/provident contribution relief is not computed from pensionContributions; scheme qualification, paying taxpayer and shared retirement limits are required (Revenue Code47(1)(ช); MR1262(35),(61); DG194)."]
  else []

/- Decree11s5(1)(ก): "ในกรณีเจ้าของเป็นผู้ให้เช่าให้หักค่าใช้จ่ายเป็นการเหมาร้อยละ 30".
2025/2026 fixed rate; https://www.rd.go.th/2375.html updated13-02-2026,
SHA2569adf70f8a1dcb47ae007534387951a0a63f98ae1cce2cad15fba5340d900e576.
The flag confirms an owned building and the standard expense choice, not subletting
or proved actual expenses. Rental allocation between taxpayers is not computed.
rentalIncome is the final nonnegative gross assessable receipt (Code40(5),43). -/
def ownedBuildingRentSupported (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) && c.adults.length == 1 &&
    (c.bool? "thOwnedBuildingRentStandard").getD false && decide (c.rentalIncome ≥ 0)

def ownedBuildingRentGross (c : HouseholdLine) : Int :=
  if ownedBuildingRentSupported c then pos c.rentalIncome else 0

def ownedBuildingRentNet (c : HouseholdLine) : Int :=
  let gross := ownedBuildingRentGross c
  gross - divR .down (3000 * gross) BP -- Decree11s5(1)(ก): "ร้อยละ 30".

/- Code47(1)(ซ): "ตามจำนวนที่จ่ายจริงแต่ไม่เกิน 10,000 บาท";
MR126 clause2(53): "ในส่วนที่เกินหนึ่งหมื่นบาทแต่ไม่เกินเก้าหมื่นบาท",
combined "ต้องไม่เกินหนึ่งแสนบาท". Fixed 2025/2026 cap (effective1Jan2007).
https://www.rd.go.th/5937.html updated17Nov2026 SHA25636ca86ae05fded89d4390a352de4f2d056038056f6971164d5f98ea10fe31dc2;
https://www.rd.go.th/2502.html updated16Nov2026 SHA256b4541eb5d2e1396353f6cadeb526297210241b5c03b79adee2e40a4ff3a27bba.
The flag confirms the eligible lender, residence acquisition/construction, mortgage
security, payment and applicable Director-General conditions; amount is the final
eligible claim. A valid owner index assigns the whole claim to one taxpayer; joint-loan apportionment is not computed. Code48(1): deduct
from assessable income after expenses, independently of the owned-rent flag. -/
/-- Code57ฉ: "เงินได้พึงประเมินที่ตนได้รับ"; a half share is used only by the
existing convention when no explicit recipient is supplied. Fixed2025/2026. -/
def adultOwnerDeclared (c : HouseholdLine) (key : String) : Bool :=
  match c.raw.getObjVal? key with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def declaredAdultOwner (c : HouseholdLine) (key : String) : Option Nat :=
  match c.int? key with
  | some owner => if 0 ≤ owner && owner < (c.adults.length : Int) then some owner.toNat else none
  | none => none

def interestShare (c : HouseholdLine) (i : Nat) : Int :=
  match declaredAdultOwner c "thInterestOwnerIndex" with
  | some owner => if i == owner then c.interest else 0
  | none => if c.adults.length == 1 then c.interest else if i == 0 then half1 c.interest else half2 c.interest

/-- Code47(1)(ซ): "ดอกเบี้ยเงินกู้ยืมที่ผู้มีเงินได้จ่าย";
MR1262(53) supplies the additional relief within the existing100000 combined cap.
The owner index identifies the one entitled claimant; joint-loan apportionment is
not inferred. The final qualified amount is deducted from that person's PIT base. -/
def qualifiedHomeLoanInterest (c : HouseholdLine) : Int :=
  let owner := declaredAdultOwner c "thHomeLoanInterestOwnerIndex"
  let single := c.adults.length == 1 && !adultOwnerDeclared c "thHomeLoanInterestOwnerIndex"
  if (single || owner.isSome) && (c.bool? "thHomeLoanInterestQualified").getD false then
    min (pos ((c.int? "homeLoanInterest").getD 0)) 100000
  else 0

def qualifiedHomeLoanInterestFor (c : HouseholdLine) (i : Nat) : Int :=
  if c.adults.length == 1 || declaredAdultOwner c "thHomeLoanInterestOwnerIndex" == some i then
    qualifiedHomeLoanInterest c
  else 0

/-- Code47bis: "ให้นำอัตราภาษีเงินได้ ... หารด้วยผลต่างของหนึ่งร้อยลบด้วยอัตราภาษีเงินได้ดังกล่าวนั้น";
"มีสิทธิได้รับเงินจำนวนที่เหลือนั้นคืน". Code48(3): final10percent is elective.
Fixed rules in2025/2026 (RD5937 updated17Nov2026). The flag confirms eligible
Thai-company taxable-profit distributions and a Thai resident or domiciled recipient;
rate is the certified actual company rate for this single-rate distribution.
A declared thDividendOwnerIndex identifies the sole recipient for separate
assessment under Code57ฉ: "เงินได้พึงประเมินที่ตนได้รับ". Without an index,
only a one-adult case establishes the recipient. Split/mixed-rate certificates
and joint-return elections are outside this input scope. -/
def dividendAssessmentOwner (c : HouseholdLine) : Option Nat :=
  if adultOwnerDeclared c "thDividendOwnerIndex" then
    declaredAdultOwner c "thDividendOwnerIndex"
  else if c.adults.length == 1 then some 0 else none

def dividendCreditAssessmentSupported (c : HouseholdLine) : Bool :=
  let rate := (c.int? "thDividendCompanyTaxRateBp").getD 0
  (c.year == 2025 || c.year == 2026) && (dividendAssessmentOwner c).isSome &&
    (c.bool? "thDividendCreditQualified").getD false &&
    (c.bool? "thDividendFinalElection") != some true &&
    decide (c.dividends ≥ 0 && rate > 0 && rate < BP)

def dividendAssessmentCredit (c : HouseholdLine) : Int :=
  if dividendCreditAssessmentSupported c then
    let rate := (c.int? "thDividendCompanyTaxRateBp").getD 0
    divR .down (rate * pos c.dividends) (BP - rate)
  else 0

def dividendAnnualIncome (c : HouseholdLine) : Int :=
  if dividendCreditAssessmentSupported c then pos c.dividends + dividendAssessmentCredit c else 0

/-- Code47bis/57ฉ, fixed2025/2026: gross-up and credit belong to the actual
recipient, and are assessed once in separate returns. -/
def dividendAnnualIncomeFor (c : HouseholdLine) (i : Nat) : Int :=
  if dividendAssessmentOwner c == some i then dividendAnnualIncome c else 0

def dividendAssessmentCreditFor (c : HouseholdLine) (i : Nat) : Int :=
  if dividendAssessmentOwner c == some i then dividendAssessmentCredit c else 0

/-- Code47(1)(ซ),(ฌ),48(1): assessed housing allowance after expenses;
original wages and paid contributions are preserved. Both2025/2026;
RD5937 version17-11-2026, source/hash/operative words in owners/TH/FIXES.md. -/
def assessedHomeLoanInterestFor (c : HouseholdLine) (i : Nat) : Int :=
  pos (intField (((TaxKernel.K.«adults».arr c.raw)[i]?).getD Lean.Json.null) "thAssessedHomeLoanInterest")

/-- Revenue Code s. 41 para 2, RD Orders P.161/2566 (Clause 1, 3: eff. 1 Jan 2024) and P.162/2566;
s. 47(2), s. 48(1)-(2), s. 57 ฉ. Both 2025 and 2026 (RD 5937 updated 17-11-2026,
dn161A.pdf, dn162A.pdf; sources/hashes/operative words in owners/TH/FIXES.md X-7e6de037).
Per-adult remitted foreign assessable income populated by `ThGlobal.ForeignRemitted`:
included in s. 48(1) progressive net income (never s. 48(3)(a) separate interest tax),
attributed to the recipient adult under s. 57 ฉ, and non-s. 40(1) amounts join the
s. 48(2) minimum-tax basis. -/
def foreignRemittedFor (c : HouseholdLine) (i : Nat) : Int :=
  pos (intField (((TaxKernel.K.«adults».arr c.raw)[i]?).getD Lean.Json.null) "thForeignRemitted")

def foreignRemittedNonEmpFor (c : HouseholdLine) (i : Nat) : Int :=
  pos (intField (((TaxKernel.K.«adults».arr c.raw)[i]?).getD Lean.Json.null) "thForeignRemittedNonEmp")

def out (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let excluded := ThTax.section4Excluded c
  let ssOf (a : Adult) : Int := if w5 && !excluded then socialSecurity a else 0
  let idx := List.range c.adults.length
  let assess (a : Adult) (i : Nat) : Int := pos a.wages + pos a.selfEmployment + pension40_1 c a i + separation40_1 c i + dividendAnnualIncomeFor c i + foreignRemittedFor c i
  let top : Nat := match c.adults with
    | [a0, a1] => if assess a1 1 > assess a0 0 then 1 else 0
    | _ => 0
  -- Code47(2),57ฉ: "สามีภริยาต่างฝ่ายต่างมีเงินได้"; ordinary taxable
  -- interest belongs to its recipient, including each equal share. Both2025/2026;
  -- RD5937 version17-11-2026, SHA/source and operative words in owners/TH/FIXES.md.
  let hasIncome (a : Adult) (i : Nat) : Bool := assess a i + pos (interestShare c i) > 0
  let familyAllowancesClaimed := (c.bool? "thFamilyAllowancesClaimed").getD true -- Revenue Code s. 47(1)(ข)–(ค).
  let person (a : Adult) (i : Nat) : Int × Int :=
    let others := (c.adults.zip idx).filter (fun (_, j) => j ≠ i)
    -- Revenue Code s. 47(1)(ข): "สามีหรือภริยาของผู้มีเงินได้ 60,000 บาท".
    -- Marriage is required in 2025 and 2026 (RD 5937, updated 17-11-2026; owners/TH/FIXES.md).
    let sp := if familyAllowancesClaimed ∧ c.isCouple ∧ c.married ∧ others.all (fun (b, j) => !hasIncome b j) then spouseAllowance else 0
    let ch := if familyAllowancesClaimed ∧ i = top then childrenAllowance (c.children.map (·.age)) 2025 (childDeductionExclusions c 2025) (childHigherEducation c) (childCourtCapacity c) else 0
    let employmentIncome := pos a.wages + pension40_1 c a i + separation40_1 c i -- Code40(1),42bis; Code47(1)(ฌ) contribution basis unchanged.
    let base := employmentIncome - expenseDeduction employmentIncome + pos a.selfEmployment + ownedBuildingRentNet c
    let net := base - personal - sp - ch - ssOf a - qualifiedHomeLoanInterestFor c i - assessedHomeLoanInterestFor c i + dividendAnnualIncomeFor c i + foreignRemittedFor c i -- Code47(1)(ซ), MR126(53), Code47bis gross-up, Code41p2, Code48(1).
    -- 2 Dec 2026: Revenue Code s. 47(7) (rd.go.th/5937.html): after the allowances of (1)-(6), donations are deducted
    -- «เท่าจำนวนที่บริจาคแต่ต้องไม่เกินร้อยละ 10 ของเงินที่เหลือนั้น»; the household's `charitable` (a qualifying donation)
    -- is taken by the adult with the higher assessable income.
    let net := net - (if i = top then min (pos c.charitable) (pos net / 10) else 0)
    let intr := interestShare c i
    -- Code48(2): rental gross stays in the non-employment minimum-tax basis.
    let t := incomeTaxWithInterest net (pos a.selfEmployment + ownedBuildingRentGross c + dividendAnnualIncomeFor c i + foreignRemittedNonEmpFor c i) intr
      (c.bool? "thInterestSeparateElection")
    -- Code48(1),48(3)(a): inclusion reports interest unless the separate tax is elected.
    (t - dividendAssessmentCreditFor c i, pos (if (c.bool? "thInterestSeparateElection") == some true then net else net + intr))
  let rs := (c.adults.zip idx).map fun (a, i) => person a i
  Out.make c "TH" "THB" (sumInts (rs.map (·.1))) (employeeSocial := sumInts (c.adults.map ssOf))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2))),
      Out.dStr "note" "interest: included under section48(1) unless an eligible section48(3)(a) separate-tax election is confirmed. Confirmed single-taxpayer owned-building standard rental expenses are included; self-employment is net of section40(8) expenses."])
    (unsupported := pensionContributionReliefUnsupported c ++
      (if ["thInterestOwnerIndex", "thHomeLoanInterestOwnerIndex", "thDividendOwnerIndex"].any (fun key => adultOwnerDeclared c key && !(declaredAdultOwner c key).isSome) then ["income or mortgage owner: declared adult index is invalid; recipient/claimant attribution unresolved"] else []) ++
      (if c.adults.any (fun a => a.wages > 0) ∧ !w5 ∧ !excluded then ["employee social security contributions and their s. 47 (1) (ฌ) deduction: ministerial regulations on rate and wage base not reached"] else []) ++
      (if c.dividends ≠ 0 && !dividendCreditAssessmentSupported c then ["dividends: annual credit requires confirmed eligible Thai-company income, recipient status and actual single company tax rate; other dividend classes and allocation are unresolved"] else []) ++
      (if c.rentalIncome ≠ 0 ∧ ownedBuildingRentSupported c = false then ["rent: owned-building standard expenses require confirmation and one taxpayer; other assets, subletting, proved actual expenses and allocation between taxpayers are not computed (Decree11s5)"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: depend on the asset (listed shares exempt; property s. 48 (4)); not modelled"] else []) ++
      (if (c.adults.zip idx).any (fun (a, i) => a.pension != 0 && (a.pension < 0 || (!(pensionClassified c i) && !(pensionExempt c i)))) then ["pensions: ordinary section40(1) treatment assumed without a specific exemption class; source/treaty and other exemption or age-relief conditions unresolved"] else []) ++
      (if c.adults.any (fun a => a.selfEmployment > 0) then ["s. 48 (2) minimum tax: assessable (gross) non-salary income is taken as the self-employment input, which the model also treats as net of expenses"] else []))

def country : Country := { code := "TH", name := "Thailand", currency := "THB", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The exemption of the first 150,000: no tax at 150,000 of net income, 5 % of the excess to 300,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard progressive 150000 = 0 ∧ progressive 300000 = 7500 ∧ progressive 500000 = 27500
/- RD 480 s. 3: no s. 48 (2) tax at 120,000 or at 1,000,000 (600 and 5,000 are "ไม่เกินห้าพันบาท"); due from 1,000,001. -/
#guard minTax 119999 = 0 ∧ minTax 120000 = 0 ∧ minTax 1000000 = 0 ∧ minTax 1000001 = 5000 ∧ minTax 2000000 = 10000
/- s. 42 bis cap reached at 200,000 of salary. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard expenseDeduction 200000 = 100000 ∧ expenseDeduction 300000 = 100000

end ThTax
