import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Iraq (federal): Income Tax Law No. 113 of 1982 as amended (CPA Order 49 of 2004, Law 48 of 2015), 2025 & 2026

Authority modelled: the federal General Commission for Taxes (الهيئة العامة للضرائب, Baghdad); the Kurdistan Region
taxes salaries under its own rules (not modelled). Official sources:
* GCT consolidated text "قانون ضريبة الدخل رقم 113 لسنة 1982 وتعديلاته" (`law/itl113.html`, GCT WP page 2029, and
  `owners/IQ/law/iq_itl113_1982_gct.pdf`);
* Direct Deduction Instructions No. 1 of 2007 (*Al-Waqai' Al-Iraqiyya* 4038 of 26/3/2007; GCT WP page 2125,
  `owners/IQ/law/gct_instr1_2007_page2125.json`);
* Federal General Budget Law No. 13 of 2023 for 2023-2025 (*Al-Waqai' Al-Iraqiyya* 4726 of 26/6/2023,
  `othertax/ot1/sources/iq_gazette4726.pdf` arts. 20 Fourth, 48: no amendment to arts. 12-13);
* GCT Assessment Year 2026 Guidelines (`owners/IQ/law/gct_guidelines_2026.pdf`, post 3593 of 6/5/2026, p. 29:
  Direct Deduction Instructions No. 1 of 2007 remain the basis for payroll tax accounting).
Provisions:
* Art. 7 (6) (أ): retirement salaries («الراتب التقاعدي») of retirees or their survivors are exempt (also Direct
  Deduction Instructions 1/2007 art. 6 First and Worker Retirement and Social Security Law 18/2023 art. 45).
* Art. 12 (1) (أ): "مبلغ مليونين وخمسمائة ألف دينار" (2,500,000) for the taxpayer (or an unmarried woman taxpayer, or
  when the wife's income is not added to the husband's) and "مبلغ مليوني دينار" (2,000,000) for the wife "اذا كانت
  الزوجة ربة بيت لا دخل لها"; (ب) 200,000 per child "بغض النظر عن عددهم"; (ج) 3,200,000 for a widow or divorcee and
  200,000 per child in her care; (5) a further 300,000 above age 63.
* Art. 13 (1) (أ): resident individual, after the art. 12 allowances, 3 % up to 250,000; 5 % to 500,000; 10 % to
  1,000,000; 15 % above.
* Art. 6 (1)-(3): the wife is a taxpayer in her own right; spouses may merge incomes when one has no taxable income or
  is below the statutory allowance.
-/

namespace IqTax
open TaxKernel

/-- Art. 13 (1) (أ) (bp). -/
def sched : Schedule := Schedule.ofList [(0, 300), (250000, 500), (500000, 1000), (1000000, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def taxOn (ti : Int) : Int := sched.tax Rule.unitDown (pos ti)

def ageExtra (a : Adult) : Int := if a.age > 63 then 300000 else 0

/-- G-res, 2026 key (2025 figures unchanged): art. 12 (1) «يمنح الشخص المقيم الأعفاءات التالية» gives the allowances to a
resident person only; art. 13 (1) (ب) «دخل الفرد غير المقيم» bears the same 3/5/10/15 % scale with no allowance.
An adult with `resident` (or `taxResident`) false is a non-resident (art. 1 (11)). -/
def nonResident26 (c : HouseholdLine) (k : Nat) : Bool :=
  let a := (TaxKernel.K.«adults».arr c.raw).getD k Lean.Json.null
  c.year ≥ 2026 && k < c.adults.length && (!TaxKernel.K.«resident».bool a true || !TaxKernel.K.«taxResident».bool a true)

/-- Worker Retirement and Social Security Law 18/2023 art. 14 Second (a): the worker's contribution, 5 % of wages and
allowances (private-sector worker, as the employer's 12 % in `IqGlobal.Social`; no art. 15 First floor or ceiling); it is
deductible from taxable income (PwC WWTS Iraq: "Contributions to a social security system"; 5 % of net salaries).
Model quality sweep, 1 Dec 2026. -/
def employee5 (a : Adult) : Int := pos a.wages * 5 / 100

def out (c : HouseholdLine) : Out :=
  let kids := c.childrenUnder 18
  let a1 := c.adult1
  -- Art. 7 (6) (أ), Direct Deduction Instructions 1/2007 art. 6 First, Law 18/2023 art. 45: retirement pensions exempt
  -- Income Tax Law 113/1982 art. 8 (8): deducted from income are «التبرعات المصروفة في العراق الى دوائر الدولة والقطاع
  -- الاشتراكي والجهات العلمية والتهذيبية والخيرية والروحانية المعترف بها قانونا», the bodies being named by the Minister
  -- of Finance. The household's `charitable` is taken as such donations, paid in Iraq and documented; it is set
  -- against the first adult's income, not below nil (3 Dec 2026).
  let don := min (pos c.charitable) (pos (a1.wages + a1.selfEmployment - employee5 a1))
  let i1 := a1.wages + a1.selfEmployment - employee5 a1 - don
  let (al1, al2, i2) := match c.adult2? with
    | some a2 =>
      let i2 := a2.wages + a2.selfEmployment - employee5 a2
      -- a housewife or retired spouse without taxable income: 2,000,000 to the earning spouse; an earning spouse: own 2,500,000
      if i2 > 0 then (2500000 + 200000 * kids + ageExtra a1, 2500000 + ageExtra a2, i2)
      else (2500000 + 2000000 + 200000 * kids + ageExtra a1, 0, 0)
    | none =>
      -- single parent: the widow/divorcee allowance (art. 12 (1) (ج)) when children are in her care
      ((if kids > 0 then 3200000 else 2500000) + 200000 * kids + ageExtra a1, 0, 0)
  let al1 := if nonResident26 c 0 then 0 else al1
  let al2 := if nonResident26 c 1 then 0 else al2
  let sep := taxOn (i1 - al1) + taxOn (i2 - al2)
  -- art. 6 (2)-(3), art. 12 (1) (أ): "أو في حالة اضافة دخلها الى دخله": merging keeping the 2,000,000 spouse allowance
  let joint := if c.married && i2 > 0 && !nonResident26 c 0 && !nonResident26 c 1 then taxOn (i1 + i2 - (2500000 + 2000000 + 200000 * kids + ageExtra a1)) else sep
  let t1 := min sep joint
  let t2 := 0
  Out.make c "IQ" "IQD" (t1 + t2) (employeeSocial := employee5 a1 + ((c.adult2?.map employee5).getD 0))
    (detail := [Out.d "taxableIncome" (pos (i1 - al1) + pos (i2 - al2)), Out.d "allowances" (al1 + al2)])
    (unsupported := ["employee social security at 5 % of wages, deducted from taxable income (Law 18/2023 art. 14 Second (a), a private-sector worker): the art. 15 First floor and 5x-minimum ceiling (nominal minimum wage unverified) and the 10 % of permanent civil servants (Law 9/2014) not applied",
      "exempt salary allowances (Instructions 1/2007 art. 6 Thirteenth up to 30 %), unattributed 1.x household interest (art. 7(15) exempts Iraqi bank deposits; non-bank/foreign interest taxed in Global), Kurdistan Region not modelled",
      "art. 12 (1) (ج) names the widow or divorcee: given here to any single parent with children (reading)"])

def country : Country :=
  { code := "IQ", name := "Iraq (federal, Income Tax Law 113/1982)", currency := "IQD", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employee5 { age := 40, wages := 12000000, selfEmployment := 0, pension := 0 } = 600000
#guard taxOn 250000 = 7500 ∧ taxOn 500000 = 20000 ∧ taxOn 1000000 = 70000 ∧ taxOn 2000000 = 220000
#guard (out { id := "ret", year := 2025, adults := [{ age := 65, wages := 0, selfEmployment := 0, pension := 12000000 }], married := false, children := [] }).incomeTax = 0

-- provenance: statute (Income Tax Law 113/1982 as amended, law/itl113.html.txt sha 7e73f420…: art. 12 (1) (أ) «مبلغ مليونين وخمسمائة ألف دينار» 2,500,000 to the taxpayer, «مليوني دينار» 2,000,000 for the wife without income, art. 12 (1) (ج) «ثلاثة ملايين ومئتي الف» 3,200,000 widow/divorcee, art. 12 (2) «مئتي ألف» 200,000 per child under 18; art. 13 scale 3/5/10/15 %; Law 18/2023 art. 14 Second (a) 5 % worker contribution)
/- Scale: tax(x) = 7,500 + 12,500 + 50,000 + 15 % (x - 1,000,000) for x > 1,000,000, rounded down.
A single, wages 12,345,684: 5 % = 617,284; income 11,728,400; less 2,500,000 = 9,228,400; tax 70,000 + 1,234,260 = 1,304,260.
B single parent, one child aged 17: allowance 3,200,000 + 200,000 = 3,400,000; 8,328,400; tax 70,000 + 1,099,260 = 1,169,260.
  With the child aged 18 instead the child does not count: as A, 1,304,260.
C married, spouse without income, two children (5, 9): allowance 2,500,000 + 2,000,000 + 400,000 = 4,900,000; 6,828,400;
  tax 70,000 + 874,260 = 944,260.
D married, one child (5): wages 12,345,685 (5 % = 617,284; 11,728,401) and spouse 1,234,567 (5 % = 61,728; 1,172,839).
  Separate: tax(11,728,401 - 2,700,000 = 9,028,401) = 1,274,260 (1,274,260.15 down) + tax(1,172,839 - 2,500,000 < 0) = 0.
  Joint: 12,901,240 - 4,700,000 = 8,201,240; tax 70,000 + 1,080,186 = 1,150,186; the lower, 1,150,186.
E married, one child (5): wages 12,345,684 (11,728,400) and 9,876,547 (5 % = 493,827; 9,382,720).
  Separate: tax(9,028,400) = 1,274,260 + tax(6,882,720) = 70,000 + 882,408 = 952,408; sum 2,226,668.
  Joint: 21,111,120 - 4,700,000 = 16,411,120; tax 70,000 + 2,311,668 = 2,381,668; the lower, 2,226,668. -/
#guard (out { id := "A", year := 2026, adults := [{ age := 40, wages := 12345684 }] }).incomeTax = 1304260
#guard (out { id := "B", year := 2026, adults := [{ age := 40, wages := 12345684 }], children := [{ age := 17 }] }).incomeTax = 1169260
#guard (out { id := "B18", year := 2026, adults := [{ age := 40, wages := 12345684 }], children := [{ age := 18 }] }).incomeTax = 1304260
#guard (out { id := "C", year := 2026, married := true, adults := [{ age := 40, wages := 12345684 }, { age := 40, wages := 0 }], children := [{ age := 5 }, { age := 9 }] }).incomeTax = 944260
#guard (out { id := "D", year := 2026, married := true, adults := [{ age := 40, wages := 12345685 }, { age := 40, wages := 1234567 }], children := [{ age := 5 }] }).incomeTax = 1150186
#guard (out { id := "E", year := 2026, married := true, adults := [{ age := 40, wages := 12345684 }, { age := 40, wages := 9876547 }], children := [{ age := 5 }] }).incomeTax = 2226668

end IqTax
