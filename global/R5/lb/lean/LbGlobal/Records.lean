import TaxKernel.Global2.Records
import R5Common
import TaxKernel.Keys

/-!
# Lebanon 2025 & 2026: Fiscal Stamp Duty (رسم الطابع المالي, OECD 4400) & Betting Ticket Duty (5120)

Primary official Arabic sources (held & hashed):
* **Decree-Law No. 67 of 05/08/1967** (قانون رسم الطابع المالي), **art. 18** as amended by **Law No. 64 of 20/10/2017 art. 2**,
  implemented by **MoF Decision No. 515/1 of 17/04/2018** (`owners/LB/law/mof_dec515_2018_stamp4pm.pdf`,
  sha256 `2a0769e13b2f7ce59141e52935ad9dbfde9548ec381c2db6e2968acba89410f4`):
  "يطبق ابتداء من تاريخ 2017/10/27، معدل رسم الطابع المالي بنسبة 4 بالألف على: كافة المستندات المنشأة الخاضعة لهذا الرسم
  وفقاً لأحكام المادتين الأولى والثانية من قانون رسم الطابع المالي": **0.4 % (`4 / 1000`)** general proportional stamp duty.
* **Table 2 annexed to DL 67/1967** as replaced by **Budget Law No. 324 of 12/02/2024 arts. 16 & 66** (OG No. 7 of 15/02/2024;
  held `law/legiliban_budget324_2024_sections.html`, sha256 `fd6e7a81...`) and amended by **Decree No. 56/2025 art. 19**
  (OG No. 11 of 13/03/2025; held `law/legiliban_budget2025_decree56.txt`, sha256 `7e81aa2c...`):
  - **Contracts (`contract`)**: 4‰ (`4 / 1000`) when stating a determined sum (`amount > 0`); LBP 100,000 fixed when
    undetermined (`amount == 0`, Table 2 item 107 "كل عقد أو اتفاق ينص على تقاضي مبلغ محتمل... 100.000").
  - **Leases (`lease`)**: Table 2 s. 7(b) "تخضع عقود إيجارات العقارات السنوية لرسم الطابع المالي النسبي على أساس بدل الإيجار
    الحقيقي كاملا عن كامل مدة العقد": 4‰ (`4 / 1000`) on full-term rent (`amount > 0`).
  - **Loans (`loan`)**: Table 2 item 75 "كل معاملة تسليف مصرفية (فتح اعتماد، إعطاء سلفة... وغيره): 100.000" -> LBP 100,000
    fixed for bank facilities (`counterparty == "bank"`); non-bank loans stating a sum -> 4‰ (`4 / 1000`, arts. 1, 2, 18).
  - **Commercial bills / promissory notes (`bill`)**: Table 2 item 104 bis "السندات التجارية على انواعها 1.5 بالالف من قيمة
    السند" -> **0.15 % (`15 / 10000`)** on `amount > 0`.
  - **Powers of attorney (`powerOfAttorney`)**: Table 2 item 102 bis (Budget Law 324/2024 art. 16) "كل صك توكيل يتضمن ذكر
    مبلغ من المال 4 بالألف" -> 4‰ (`4 / 1000`) when `amount > 0`; Table 2 item 102 without stated sum -> LBP 100,000 special
    (default) / LBP 200,000 general (`class == "general"`).
  - **Receipts (`receipt`)**: Table 2 item 94 "كل إيصال أو ورقة أو فاتورة يثبت استلام أو إيداع نقود أو أوراق مالية تجارية...
    20.000" -> LBP 20,000 fixed (item 96 exemption for goods receipts <= LBP 1 m and telecom receipts LBP 100,000 noted).
  - **Insurance policies (`insurancePolicy`)**:
    * Proportional duty on premiums (`amount > 0`, Table 2 items 87–88): transport (`class == "transport"`) **3 %**; other
      non-life branches (default) **5 %**; life (`class == "life"`) and reinsurance (`class == "reinsurance"`) exempt (0).
    * Fixed contract duty on original + duplicate (2 copies, Table 2 item 84 "عن النسخة الأصلية وعن نسخة ثانية"):
      LBP 40,000 (2 x 20,000) before 13/03/2025 (Budget Law 324/2024 art. 66); LBP 200,000 (2 x 100,000) from 13/03/2025
      and all of 2026 (Decree 56/2025 art. 19).
  - **Cheques (`cheque`)**: exempt under Table 2 item 79 ("الشيكات وشيكات المسافرين وكتب الاعتماد وسندات السحب لدى الاطلاع").
  - **Betting club stakes (`gambling`, `kind == "betting"`, `role == "operator"`)**: Table 2 item 110 "مجموع قيمة تذاكر الرهان
    المباعة: 10 بالمئة (عشرة بالمئة) من قيمة المجموع ويقتطع الرسم من قبل مؤسسة الرهان" -> **10 %** (`oecd := .goodsOther`, 5120).
* **2026 currency**: MoF Citizen Budget 2026 (`y2026/research/src/lb/vf4/cb2026.pdf`, Law No. 40/2026 arts. 24–25, 35)
  changes stamp administration (monthly e-filing of fixed receipt stamp) without altering any stamp duty rate or Table 2 tariff.
**Grade A** (dated primary Arabic statute texts read).
-/

namespace LbGlobal
open TaxKernel TaxKernel.Global R5Common

def stampTaxName : String := "رسم الطابع المالي (Fiscal stamp duty)"
def bettingTaxName : String := "رسم الطابع المالي على تذاكر الرهان (Betting ticket stamp duty)"

def stampLevies : List RecordLevy :=
  [ -- 1. Contracts: 4 per thousand when amount > 0; LBP 100,000 fixed when undetermined (amount == 0)
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["contract"], base := .field "amount", above := 0,
      rate := { bands := [{ rateNum := 4 }], rateDen := 1000 },
      statute := "DL 67/1967 arts. 1, 2, 18 (Law 64/2017 art. 2; MoF Decision 515/1/2018 art. 2): 4 per thousand proportional stamp duty on contracts stating a determined sum" },
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["contract"], conds := [.atMost TaxKernel.K.«amount» 0], base := .none, fixed := 100000,
      statute := "DL 67/1967 Table 2 item 107 (Budget Law 324/2024 art. 66): LBP 100,000 fixed stamp duty per signed copy of contract with undetermined amount" },
    -- 2. Leases: 4 per thousand on full-term rent
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["lease"], base := .field "amount", above := 0,
      rate := { bands := [{ rateNum := 4 }], rateDen := 1000 },
      statute := "DL 67/1967 Table 2 s. 7(b) (Budget Law 324/2024 art. 66; Law 64/2017 art. 2): 4 per thousand proportional stamp duty on full-term real rent" },
    -- 3. Loans: bank credit facility LBP 100,000 fixed (item 75); non-bank loan contract 4 per thousand
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["loan"], conds := [.text TaxKernel.K.«counterparty» ["bank"]], base := .none, fixed := 100000,
      statute := "DL 67/1967 Table 2 item 75 (Budget Law 324/2024 art. 66): LBP 100,000 fixed stamp duty on bank credit facilities" },
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["loan"], conds := [.textOr TaxKernel.K.«counterparty» ["individual", "company", "state", "nonResident", "other"] "other"],
      base := .field "amount", above := 0,
      rate := { bands := [{ rateNum := 4 }], rateDen := 1000 },
      statute := "DL 67/1967 arts. 1, 2, 18 (Law 64/2017 art. 2; MoF Decision 515/1/2018 art. 2): 4 per thousand proportional stamp duty on non-bank loan deeds" },
    -- 4. Commercial bills / promissory notes: 1.5 per thousand (item 104 bis)
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["bill"], base := .field "amount", above := 0,
      rate := { bands := [{ rateNum := 15 }], rateDen := 10000 },
      statute := "DL 67/1967 Table 2 item 104 bis (Budget Law 324/2024 art. 66): 1.5 per thousand proportional stamp duty on commercial bills and promissory notes" },
    -- 5. Powers of attorney: 4 per thousand if stating money (item 102 bis); else LBP 100k special / 200k general (item 102)
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["powerOfAttorney"], base := .field "amount", above := 0,
      rate := { bands := [{ rateNum := 4 }], rateDen := 1000 },
      statute := "DL 67/1967 Table 2 item 102 bis (Budget Law 324/2024 art. 16): 4 per thousand proportional stamp duty on power of attorney stating a sum of money" },
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["powerOfAttorney"], conds := [.atMost TaxKernel.K.«amount» 0, .text TaxKernel.K.«class» ["general"]],
      base := .none, fixed := 200000,
      statute := "DL 67/1967 Table 2 item 102 (Budget Law 324/2024 art. 66): LBP 200,000 fixed stamp duty on general power of attorney without stated sum" },
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["powerOfAttorney"], conds := [.atMost TaxKernel.K.«amount» 0, .textOr TaxKernel.K.«class» ["special"] "special"],
      base := .none, fixed := 100000,
      statute := "DL 67/1967 Table 2 item 102 (Budget Law 324/2024 art. 66): LBP 100,000 fixed stamp duty on special power of attorney without stated sum" },
    -- 6. Receipts: telecom subscriber bill receipt LBP 100,000 (item 94); goods receipt exempt <= LBP 1 m (item 96) / 20,000 above; general receipt LBP 20,000 (item 94)
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["receipt"], conds := [.text TaxKernel.K.«class» ["telecom"]], base := .none, fixed := 100000,
      statute := "DL 67/1967 Table 2 item 94 (Budget Law 324/2024 art. 66; unchanged 2026 Law 40/2026 art. 35): LBP 100,000 fixed stamp duty on telecom/internet subscriber bill receipts" },
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["receipt"], conds := [.text TaxKernel.K.«class» ["goods"], .above TaxKernel.K.«amount» 1000000], base := .none, fixed := 20000,
      statute := "DL 67/1967 Table 2 items 94 & 96 (Budget Law 324/2024 art. 66): LBP 20,000 fixed stamp duty on goods receipts exceeding LBP 1,000,000 (<= LBP 1 m exempt under item 96)" },
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["receipt"], conds := [.textOr TaxKernel.K.«class» ["general", "other"] "general"], base := .none, fixed := 20000,
      statute := "DL 67/1967 Table 2 item 94 (Budget Law 324/2024 art. 66; unchanged 2026 Law 40/2026 art. 35): LBP 20,000 fixed stamp duty per receipt" },
    -- 7. Insurance policies: proportional premium duty (items 87-88: 3 % transport, 5 % other non-life, life/reinsurance exempt)
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["insurancePolicy"], conds := [.text TaxKernel.K.«class» ["transport"]],
      base := .field "amount", above := 0,
      rate := { bands := [{ rateNum := 3 }], rateDen := 100 },
      statute := "DL 67/1967 Table 2 item 87 (Budget Law 324/2024 art. 66): 3 % proportional stamp duty on transport insurance premiums" },
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["insurancePolicy"], conds := [.textOr TaxKernel.K.«class» ["general", "property", "motor", "liability", "health", "other"] "general"],
      base := .field "amount", above := 0,
      rate := { bands := [{ rateNum := 5 }], rateDen := 100 },
      statute := "DL 67/1967 Table 2 item 87 (Budget Law 324/2024 art. 66): 5 % proportional stamp duty on non-life insurance premiums (item 88 exempts life & reinsurance)" },
    -- 8. Insurance policies: fixed contract stamp on original + duplicate (item 84: 2 x 20k pre-13/03/2025; 2 x 100k from 13/03/2025 & 2026)
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["insurancePolicy"], base := .none, fixed := 200000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
      statute := "DL 67/1967 Table 2 item 84 (Decree 56/2025 art. 19, from 13/03/2025 & 2026): LBP 100,000 x 2 mandatory copies (original + duplicate) = LBP 200,000" },
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["insurancePolicy"], base := .none, fixed := 40000, validTo := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
      statute := "DL 67/1967 Table 2 item 84 (Budget Law 324/2024 art. 66, before 13/03/2025): LBP 20,000 x 2 mandatory copies (original + duplicate) = LBP 40,000" },
    -- 9. Share-transfer deeds (unlisted/private transfers stating a sum): 4 per thousand (arts. 1, 2, 18; exchange orders exempt item 83)
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["shareTransfer"], base := .field "amount", above := 0,
      rate := { bands := [{ rateNum := 4 }], rateDen := 1000 },
      statute := "DL 67/1967 arts. 1, 2, 18 (Law 64/2017 art. 2; MoF Decision 515/1/2018 art. 2): 4 per thousand proportional stamp duty on private share-transfer deeds stating a sum (stock-exchange orders exempt under Table 2 item 83)" },
    -- 9b. Unpaid invoices (class == "invoice", Table 2 item 95): LBP 20,000 fixed
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["other"], conds := [.text TaxKernel.K.«class» ["invoice"]], base := .none, fixed := 20000,
      statute := "DL 67/1967 Table 2 item 95 (Budget Law 324/2024 art. 66: فاتورة غير مسددة): LBP 20,000 fixed stamp duty on unpaid invoice" },
    -- 9c. Personal guarantees (class == "guarantee", Table 2 items 101 & 104): 4 per thousand when sum stated, LBP 100,000 without sum
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["other"], conds := [.text TaxKernel.K.«class» ["guarantee"]], base := .field "amount", above := 0,
      rate := { bands := [{ rateNum := 4 }], rateDen := 1000 },
      statute := "DL 67/1967 Table 2 item 104 (Budget Law 324/2024 art. 66: الكفالات الشخصية التي تتضمن ذكر مبلغ من المال 4 بالألف): 4 per thousand proportional stamp duty" },
    { list := .documents, oecd := .transactions, tax := stampTaxName,
      kinds := ["other"], conds := [.text TaxKernel.K.«class» ["guarantee"], .atMost TaxKernel.K.«amount» 0], base := .none, fixed := 100000,
      statute := "DL 67/1967 Table 2 item 101 (Budget Law 324/2024 art. 66: كل تعهد أو كفالة شخصية دون ذكر مبلغ من المال): LBP 100,000 fixed stamp duty" },
    -- 10. Betting club stakes (operator): 10 % on stakes sold (Table 2 item 110)
    { list := .gambling, oecd := .goodsOther, tax := bettingTaxName,
      kinds := ["betting"], conds := [.textOr TaxKernel.K.«role» ["operator"] "player"],
      base := .field "stakes", above := 0,
      rate := { bands := [{ rateNum := 10 }], rateDen := 100 },
      statute := "DL 67/1967 Table 2 item 110 (Budget Law 324/2024 art. 66): 10 % proportional stamp duty withheld by betting operators on total stakes sold" } ]

def recordsName : String := "4400 رسم الطابع المالي; 5120 رسم تذاكر الرهان"

def recordsFamily : Family := recordLevyFamily recordsName stampLevies

def recordsUnsupported (g : CanonGlobal) : List String := recordLevyNotes stampLevies g
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem recordsFamily_noRecords (args : List String) (g : CanonGlobal) (prior : List Charge)
    (h1 : TaxKernel.K.«documents».propVal g.raw = none) (h2 : TaxKernel.K.«gambling».propVal g.raw = none) :
    recordsFamily.run args g prior = [] :=
  recordLevyFamily_noRecords recordsName stampLevies g args prior (fun l hl => by
    simp only [stampLevies, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact h1 | exact h2)

-- Guards: DL 67/1967 stamp duty & betting ticket stamp duty
private def glR (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

private def duesR (g : CanonGlobal) : List Int := (recordsFamily.run [] g []).map (·.due)

-- Contract 100 m -> 4 per thousand = 400,000; undetermined (amount 0) -> 100,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duesR (glR "{\"id\":\"s1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"s1\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"contract\",\"amount\":100000000}]}") == [400000]
#guard duesR (glR "{\"id\":\"s2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"s2\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"contract\",\"amount\":0}]}") == [100000]
-- Commercial bill 100 m -> 1.5 per thousand = 150,000; cheque -> exempt (0 charges)
#guard duesR (glR "{\"id\":\"s3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"s3\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"bill\",\"amount\":100000000},{\"kind\":\"cheque\",\"amount\":50000000}]}") == [150000]
-- Bank loan -> 100,000 fixed; private loan 100 m -> 400,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duesR (glR "{\"id\":\"s4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"s4\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"loan\",\"amount\":100000000,\"counterparty\":\"bank\"},{\"kind\":\"loan\",\"amount\":100000000,\"counterparty\":\"company\"}]}") == [100000, 400000]
-- Insurance policy 10 m premium (non-life): 5 % = 500,000 + fixed 200,000 (post 13/03/2025) / 40,000 (pre)
#guard duesR (glR "{\"id\":\"s5\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"s5\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"amount\":10000000,\"date\":\"2025-04-01\"}]}") == [500000, 200000]
#guard duesR (glR "{\"id\":\"s6\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"s6\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"amount\":10000000,\"date\":\"2025-02-01\"}]}") == [500000, 40000]
-- Life insurance policy 10 m (2026, undated): 0 % premium (exempt) + 200,000 fixed (item 84)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duesR (glR "{\"id\":\"s7\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"s7\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"amount\":10000000,\"class\":\"life\"}]}") == [200000]
-- Share transfer deed 500 m -> 4 per thousand = 2,000,000
#guard duesR (glR "{\"id\":\"s9\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"s9\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"shareTransfer\",\"amount\":500000000}]}") == [2000000]
-- Receipts: general 20k, telecom 100k, goods <= 1m exempt (0), goods > 1m 20k
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duesR (glR "{\"id\":\"s10\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"s10\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"receipt\"},{\"kind\":\"receipt\",\"class\":\"telecom\"},{\"kind\":\"receipt\",\"class\":\"goods\",\"amount\":1000000},{\"kind\":\"receipt\",\"class\":\"goods\",\"amount\":1500000}]}") == [100000, 20000, 20000]
-- Unpaid invoice -> 20k; personal guarantee 100 m -> 400k; undetermined guarantee -> 100k
#guard duesR (glR "{\"id\":\"s11\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"s11\",\"adults\":[{\"age\":40,\"wages\":0}]},\"documents\":[{\"kind\":\"other\",\"class\":\"invoice\"},{\"kind\":\"other\",\"class\":\"guarantee\",\"amount\":100000000},{\"kind\":\"other\",\"class\":\"guarantee\",\"amount\":0}]}") == [20000, 400000, 100000]
-- Betting operator 50 m stakes -> 10 % = 5 m; player -> 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duesR (glR "{\"id\":\"s8\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"s8\",\"adults\":[{\"age\":40,\"wages\":0}]},\"gambling\":[{\"kind\":\"betting\",\"stakes\":50000000,\"role\":\"operator\"},{\"kind\":\"betting\",\"stakes\":50000000,\"role\":\"player\"}]}") == [5000000]

end LbGlobal
