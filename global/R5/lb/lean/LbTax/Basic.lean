import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Lebanon: personal income tax (Decree-Law 144 of 12 June 1959, Title I & Title II), 2025 & 2026

Sources (held copies in `global/R5/lb/law/` and `world/B06-mena/lb/law/`):
* **Decree-Law No. 144 of 12 June 1959** (قانون ضريبة الدخل), Ministry of Finance consolidated text (`itl.nfkc.txt`,
  sha256 `2f5fe07a...`) and Lebanese University Legal Informatics Centre (`legiliban.ul.edu.lb`, lawId=185603):
  - **Title II (salaries and wages, arts. 47-59)**:
    * art. 47(4) (Law 11/2017, fetched `LawArticleID=1064134`): statutory retirement pensions exempt;
    * art. 50(1) (`itl.nfkc.txt`): "لاجل تحديد الواردات الصافية، تنزل من الواردات غير الصافية المذكورة في المادة السابقة:
      -1 المبالغ المحسومة والمدفوعة للتقاعد وفقا للقوانين والانظمة النافذة": statutory retirement pension deductions
      (`c.pensionContributions`) deducted from gross Title II wages before art. 56/31 family deduction & art. 58 brackets;
    * art. 56 (Law 144/2019, fetched `LawArticleID=1064141`): "بعد أن ينزل منها لكل شخص طبيعي من المكلفين التنزيل العائلي
      وفقاً لأحكام المادة 31 من قانون ضريبة الدخل ضمن ذات الشروط";
    * art. 57: an employee who simultaneously carries on a Title I activity "لا يستفيد إلا من التنزيل المنصوص عليه في الباب الأول"
      (takes only the Title I art. 31 family deduction, none on Title II wages);
    * art. 58 as replaced by **Budget Law No. 324 of 12/02/2024 art. 47** (`legiliban_budget324_2024_art46-50.txt`, sha256 `57f2017ac55d...`):
      2 % up to 360,000,000 LBP; 4 % to 900,000,000; 7 % to 1,800,000,000; 11 % to 3,600,000,000;
      15 % to 7,200,000,000; 20 % to 13,500,000,000; 25 % above.
  - **Title I (profits of commercial, industrial and non-commercial professions of natural persons, arts. 31-32)**:
    * art. 31 as replaced by **Budget Law No. 324 of 12/02/2024 art. 49** (`legiliban_budget324_2024_art46-50.txt`):
      "مبلغ /450,000,000/ ل.ل." per natural person, plus "/225,000,000/" if married and "/45,000,000/" per dependent child
      (at most five); if both spouses practice a profession or hold an employment ("في حال كان كل من الزوجين يتعاطى مهنة أو يشغل وظيفة")
      each takes the single deduction and the children deduction is shared equally;
    * art. 32 as replaced by **Budget Law No. 324 of 12/02/2024 art. 46** (`legiliban_budget324_2024_art46-50.txt`):
      4 % up to 540,000,000 LBP; 7 % to 1,440,000,000; 12 % to 3,240,000,000; 16 % to 6,240,000,000;
      21 % to 13,500,000,000; 25 % above; "عند حساب الضريبة يترك من الربح الخاضع لها ما كان دون العشرة الاف ليرة"
      (taxable profit stepped down to whole LBP 10,000).
* **Title I charitable donations (art. 7(9) & Decree 14913/1970 as amended by Decree 1785/1979, held OCR**
  `owners/LB/law/mof_decree14913_1970_donations.pdf`, sha256 `b3177d3e...`): "يرفع الحد الأقصى للهبات والمساعدات التي يمكن
  تنزيلها من الأرباح الخاضعة لضريبة الدخل إلى عشرة بالمئة من قيمة الأرباح السنوية الصافية للمكلف المتبرع عندما تكون هذه المبالغ
  مدفوعة إلى مؤسسات ذات منفعة عامة": charitable donations (`c.charitable`) deductible up to **10 %** of net annual Title I
  profit (`selfEmployment`), not deductible against Title II wages (art. 50).
* **Confirmed statutory exemptions**: art. 5(5) agricultural/farm producers (`المستثمرون الزراعيون`, unless sold in a dedicated
  shop or processed); art. 47(4) statutory retirement pensions; art. 47(9) statutory severance / end-of-service indemnities
  (`تعويض الصرف من الخدمة المدفوع وفقا للقوانين النافذة في لبنان`).
* **2025 & 2026**: Decree 56/2025 (`legiliban_budget2025_decree56.txt`) and primary 2026 Budget Law No. 40 of 10/02/2026
  (`owners/LB/law/mof_budget2026_law40.pdf`, sha256 `3b476a22...`, & MoF Citizen Budget 2026 `cb2026.pdf`) do not amend
  arts. 7(9), 31, 32, 50, 56, 57 or 58.
* Title III (movable capital income), Built Property Tax (rental income), and NSSF employee 2 % sickness/maternity
  contributions are modelled in the kernel 2.0 families (`LbGlobal.CapitalIncome`, `LbGlobal.Property`, `LbGlobal.Social`).
-/

namespace LbTax
open TaxKernel

/-- Art. 58 (Title II salaries & wages) as rewritten by Law 324/2024 art. 47 (bp). -/
def sched : Schedule :=
  Schedule.ofList [(0, 200), (360000000, 400), (900000000, 700), (1800000000, 1100), (3600000000, 1500),
    (7200000000, 2000), (13500000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- Art. 32 (Title I natural-person business & professional profits) as rewritten by Law 324/2024 art. 46 (bp). -/
def title1Sched : Schedule :=
  Schedule.ofList [(0, 400), (540000000, 700), (1440000000, 1200), (3240000000, 1600), (6240000000, 2100),
    (13500000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem title1Sched_valid : TaxKernel.Schedule.wf title1Sched = true := by decide

def single : Int := 450000000
def married : Int := 225000000
def perChild : Int := 45000000

def taxOn (ti : Int) : Int := sched.tax Rule.unitDown (pos ti)

/-- Art. 32 final sentence: fractions of taxable profit below LBP 10,000 are dropped. -/
def stepDown10k (x : Int) : Int := (pos x / 10000) * 10000

def title1TaxOn (ti : Int) : Int := title1Sched.tax Rule.unitDown (stepDown10k ti)

/-- Individual tax on (netWages, selfEmployment) given art. 31 family deduction `d`.
Under art. 57, if the taxpayer has Title I income (`se > 0`), the art. 31 deduction applies only to Title I (`se`)
and not to Title II (`w`). -/
def personTax (w se d : Int) : Int × Int :=
  if se > 0 then
    let tiSe := stepDown10k (se - d)
    (title1Sched.tax Rule.unitDown tiSe + taxOn w, tiSe + w)
  else
    let tiW := pos (w - d)
    (taxOn tiW, tiW)

def out (c : HouseholdLine) : Out :=
  let kids := min (c.childrenUnder 18) 5
  let a1 := c.adult1
  let rawW1 := pos a1.wages
  let se1 := pos a1.selfEmployment
  let e1 := rawW1 > 0 || se1 > 0
  let (d1, d2, rawW2, se2) := match c.adult2? with
    | some a2 =>
      let w2 := pos a2.wages
      let se2 := pos a2.selfEmployment
      let e2 := w2 > 0 || se2 > 0
      if e1 && e2 then
        (single + perChild * kids / 2, single + perChild * kids - perChild * kids / 2, w2, se2)
      else if e1 then (single + (if c.married then married else 0) + perChild * kids, 0, 0, 0)
      else if e2 then (0, single + (if c.married then married else 0) + perChild * kids, w2, se2)
      else (single + (if c.married then married else 0) + perChild * kids, 0, 0, 0)
    | none => (single + (if c.married then married else 0) + perChild * kids, 0, 0, 0)
  -- Art. 50(1): statutory retirement pension deductions reduce gross Title II wages
  let pen := pos c.pensionContributions
  let p1 := min pen rawW1
  let p2 := min (pen - p1) rawW2
  let w1 := rawW1 - p1
  let w2 := rawW2 - p2
  -- Art. 7(9) & Decree 14913/1970 (Decree 1785/1979): charitable donations to public-benefit institutions
  -- deductible up to 10 % of Title I net annual profit (selfEmployment); not deductible against Title II wages (art. 50)
  let ch := pos c.charitable
  let ch1 := min ch (se1 * 1000 / 10000)
  let ch2 := min (ch - ch1) (se2 * 1000 / 10000)
  let netSe1 := se1 - ch1
  let netSe2 := se2 - ch2
  let (t1, ti1) := personTax w1 netSe1 d1
  let (t2, ti2) := personTax w2 netSe2 d2
  let t := t1 + t2
  Out.make c "LB" "LBP" t
    (detail := [Out.d "taxableIncome" (ti1 + ti2), Out.d "familyDeduction" (d1 + d2), Out.d "pensionDeduction" (p1 + p2),
      Out.d "charitableDeduction" (ch1 + ch2)])
    (unsupported := ["art. 50(1) pension deduction assumes statutory/approved retirement deductions; deemed/estimated profit regimes (arts. 18-27) not modelled (selfEmployment taxed on art. 32 real-profit scale)",
      "2025 (Decree 56/2025) & 2026 (Budget Law 40/2026): no change to arts. 7(9), 31, 32, 50, 56, 57, 58"]
      ++ (if ch > 0 then ["art. 7(9) & Decree 1785/1979: 10 % Title I charitable donation cap assumes recognized public-benefit institutions (not deductible against Title II wages)"] else []))

def country : Country :=
  { code := "LB", name := "Lebanon (Decree-Law 144/1959, Title I & II; Budget Law 324/2024)", currency := "LBP", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide
theorem title1Sched_progressive : title1Sched.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOn 360000000 = 7200000 ∧ taxOn 900000000 = 28800000 ∧ taxOn 13500000000 = 2089800000
-- Title I art. 32: 1,450 m - 450 m = 1,000 m -> 540 m x 4 % + 460 m x 7 % = 21.6 m + 32.2 m = 53.8 m
#guard title1TaxOn 1000000000 = 53800000
-- Art. 57 combined wages 500 m + selfEmployment 1,000 m, single deduction 450 m -> Title I on 550 m (22.3 m) + Title II on 500 m (12.8 m) = 35.1 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (personTax 500000000 1000000000 450000000).1 = 35100000
-- Art. 50(1) pension deduction: wages 1,000 m, pensionContributions 190 m -> net wages 810 m - 450 m = 360 m -> 7.2 m
#guard (out { id := "p", adults := [{ age := 40, wages := 1000000000 }], pensionContributions := 190000000 }).incomeTax == 7200000
-- Art. 7(9) & Decree 1785/1979: selfEmployment 2,000 m, charitable 300 m -> capped at 10 % (200 m) -> netSe 1,800 m - 450 m = 1,350 m -> 540 m x 4 % + 810 m x 7 % = 78.3 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "ch1", adults := [{ age := 40, wages := 0, selfEmployment := 2000000000 }], charitable := 300000000 }).incomeTax == 78300000
-- Art. 31: single-adult married household receives LBP 225 m married supplement (1,800 m - 675 m = 1,125 m -> 44.55 m)
#guard (out { id := "m1", adults := [{ age := 40, wages := 1800000000 }], married := true }).incomeTax == 44550000
-- Wages-only household: charitable not deductible under art. 50
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "ch2", adults := [{ age := 40, wages := 810000000 }], charitable := 100000000 }).incomeTax == 7200000

end LbTax
