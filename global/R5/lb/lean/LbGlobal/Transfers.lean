import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Lebanon 2025 & 2026: inheritance and gift duty (رسم الانتقال والهبات, 4300)

Decree-Law No 146 of 12/06/1959 (فرض رسم انتقال على الأموال المنقولة وغير المنقولة), texts from legiliban.ul.edu.lb
(law id 185602; amended-articles list `AmendedArticles.aspx?lawId=185602`):
* rate table annexed to the law as replaced by **Budget Law 324/2024 art. 50** (OG 7 of 15/02/2024; the 2025 budget,
  Decree 56/2025, and 2026 budget leave the table unchanged): duty by slices of each heir/donee taxable share, five classes:
  (1) descendants and spouses, (2) parents, (3) ascendants other than parents, brothers and sisters, (4) uncles, aunts,
  nephews and nieces, (5) all others. Slices (LBP) to 1.8 bn / 3.6 bn / 6 bn / 12 bn / 21 bn / above:
  3-5-7-10-12-12 %, 6-9-12-16-18-18 %, 9-12-16-20-24-24 %, 12-16-21-26-31-36 %, 16-21-27-33-39-45 %.
* **Inheritance — art. 9(5)** exempt part of each net share as replaced by **Decree 56/2025 art. 23** (2025 budget, OG 11
  of 13/03/2025, `law/legiliban_budget2025_decree56.txt`, sha256 `7e81aa2c...`):
  descendants, spouses and parents LBP 2,400 m; ascendants other than parents, brothers and sisters 960 m; other heirs 480 m.
* **Gifts — art. 16** as replaced by **Decree 56/2025 art. 24** (`law/legiliban_budget2025_decree56.txt`):
  "تعفى أيضاً كل هبة لا تتجاوز قيمتها ستة وتسعون مليون ليرة. وإذا زادت يستوفى الرسم على الزيادة إلا إذا كان الموهوب له
  مؤسسة خيرية أو جمعية رياضية أو ثقافية أو فنية أو خيرية أو دينية بما فيها الأوقاف الدينية فيشمل الإعفاء مبلغ ستة مليارات
  ليرة": exempt up to LBP 96 m (LBP 6,000 m for a charitable/religious/cultural/artistic/sports institution); excess taxed
  on the annexed schedule by recipient relation class.
* **Flat 0.5 % additional duty — art. 43** as replaced by **Decree 56/2025 art. 26** (`law/legiliban_budget2025_decree56.txt`):
  "علاوة على رسوم الانتقال المحددة في الجدول الملحق بهذا المرسوم الإشتراعي يفرض رسم انتقال مقطوع قدره خمسة بالألف على جميع
  الحقوق والأموال المنقولة وغير المنقولة التي تؤول إلى الغير باستثناء الدولة والبلديات واتحادات البلديات بطريق الإرث أو الوصية
  أو الهبة أو الوقف، أو بأي طريق آخر بلا عوض يعادل قيمتها الحقيقة. يتوجب هذا الرسم الإضافي المقطوع على الجزء من مجموع قيمة
  الحقوق والأموال والقيم المنتقلة غير الصافي الذي يتجاوز ملياران وأربعماية مليون ليرة لبنانية، ويعتبر من الديون والالتزامات
  المترتبة على مجموع العناصر المذكورة": 0.5 % (`50 bp`) on the gross value of inheritance (or gift) transfers exceeding
  LBP 2,400,000,000; treated as a deductible liability reducing the gross shares before the progressive schedule.
Classes from the kernel relation: child, grandchild, spouse -> 1; parent -> 2; sibling -> 3; nieceNephew -> 4;
otherRelative, unrelated, charity -> 5 (gifts to charity carry the LBP 6 bn exemption). The art. 9(5) add-ons (disabled child,
minor child per year under 18, dependent spouse and children, capped at 2,400 m) are not computed.
**Grade A** (dated statute texts read).

# Lebanon 2025 & 2026: proportional land-registry transfer fee on sales (رسم الفراغ, 4400; pass 3p)

Decree-Law No 20 of 18/12/1939 (legiliban law id 187892) art. 1 as amended; Decree-Law No 148 of 12/06/1959 table 2 item 1
as replaced by **Budget Law No 10 of 15/11/2022 art. 92** (`law/legiliban_law10_2022_art92.png`): **3 % for Lebanese and
5 % for non-Lebanese** buyers. Art. 3 (Law 10/2022 art. 76): base = max(price, assessed). **Grade B** (legiliban reprint).
-/

namespace LbGlobal
open TaxKernel TaxKernel.Global R5Common

def intiqalSched (r0 r1 r2 r3 r4 r5 : Int) : Schedule :=
  Schedule.ofUpper [(1800000000, r0), (3600000000, r1), (6000000000, r2), (12000000000, r3), (21000000000, r4)] r5

/-- DL 146/1959 art. 9(5) (Decree 56/2025 art. 23 & 2026 Budget Law No. 40/2026 art. 45):
minor child heir add-on = LBP 96,000,000 per year separating the minor child from age 18, capped at LBP 2,400,000,000. -/
def minorChildAddon (t : Transfer) : Int :=
  if t.kind == .inheritance && t.relation == .child && t.recipientAge < 18 then
    min 2400000000 ((18 - (t.recipientAge : Int)) * 96000000)
  else 0

def intiqal : InheritanceTax :=
  { name := "رسم الانتقال",
    classOf := fun r => match r with
      | .child | .grandchild | .spouse => 0
      | .parent => 1
      | .sibling => 2
      | .nieceNephew => 3
      | _ => 4,
    classes := [{ allowance := 2400000000, sched := intiqalSched 300 500 700 1000 1200 1200 },
                { allowance := 2400000000, sched := intiqalSched 600 900 1200 1600 1800 1800 },
                { allowance := 960000000, sched := intiqalSched 900 1200 1600 2000 2400 2400 },
                { allowance := 480000000, sched := intiqalSched 1200 1600 2100 2600 3100 3600 },
                { allowance := 480000000, sched := intiqalSched 1600 2100 2700 3300 3900 4500 }],
    extraAllowance := minorChildAddon }

-- provenance: property (well-formedness of the parameter record)
theorem intiqal_valid : TaxKernel.Global.InheritanceTax.wf intiqal = true := by decide

/-- DL 146/1959 art. 16 as replaced by Decree 56/2025 art. 24: gifts exempt up to LBP 96 m (LBP 6 bn for charity);
excess taxed on the annexed schedule (Budget Law 324/2024 art. 50) by recipient class. -/
def hiba : InheritanceTax :=
  { name := "رسم الانتقال على الهبات",
    classOf := fun r => match r with
      | .child | .grandchild | .spouse => 0
      | .parent => 1
      | .sibling => 2
      | .nieceNephew => 3
      | .charity => 5
      | _ => 4,
    classes := [{ allowance := 96000000, sched := intiqalSched 300 500 700 1000 1200 1200 },
                { allowance := 96000000, sched := intiqalSched 600 900 1200 1600 1800 1800 },
                { allowance := 96000000, sched := intiqalSched 900 1200 1600 2000 2400 2400 },
                { allowance := 96000000, sched := intiqalSched 1200 1600 2100 2600 3100 3600 },
                { allowance := 96000000, sched := intiqalSched 1600 2100 2700 3300 3900 4500 },
                { allowance := 6000000000, sched := intiqalSched 1600 2100 2700 3300 3900 4500 }] }

-- provenance: property (well-formedness of the parameter record)
theorem hiba_valid : TaxKernel.Global.InheritanceTax.wf hiba = true := by decide

/-- DL 146/1959 art. 43 (Decree 56/2025 art. 26): flat 0.5 % duty on gross transfer value exceeding LBP 2.4 bn,
deducted proportionally as a liability from the transfers before the progressive schedule. -/
def art43Threshold : Int := 2400000000

def withArt43 (ev : String) (ts : List Transfer) : List Charge × List Transfer :=
  if ts.isEmpty then ([], []) else
  let gross := isum (ts.map fun t => pos t.value)
  let excess := pos (gross - art43Threshold)
  let due := divR .down (50 * excess) BP
  if due == 0 || gross == 0 then ([], ts) else
  let ch := charge .estate "رسم الانتقال المقطوع (المادة 43)" gross (fun _ => excess) (fun _ => due)
    (event := ev)
    (statute := "DL 146/1959 art. 43 (Decree 56/2025 art. 26: 0.5 % flat duty above LBP 2.4 bn, deductible from gross estate/transfer)")
  let tsNet := ts.map fun t =>
    let share := divR .down (due * pos t.value) gross
    { t with value := pos (pos t.value - share) }
  ([ch], tsNet)

/-- nationality of the buyer (1.x convention; `national` by default) -/
def lbNationality (g : CanonGlobal) : String :=
  match g.raw.getObjValAs? String "nationality" with
  | .ok s => s
  | .error _ => match g.household.raw.getObjValAs? String "nationality" with
    | .ok s => s
    | .error _ => "national"

/-- DL 148/1959 table 2 item 1 as replaced by Law 10/2022 art. 92: 3 % (Lebanese) / 5 % (non-Lebanese) -/
def rasmFaragh (lebanese : Bool) : TransferDuty :=
  { name := "رسم الفراغ (proportional transfer fee on sales)", sched := Schedule.flat (if lebanese then 300 else 500),
    higherOfAssessed := true }

def rasmFaraghStatute (lebanese : Bool) : String :=
  "DL 20/1939 art. 1, 3 (Law 10/2022 art. 76); DL 148/1959 table 2 item 1 as replaced by Law 10/2022 art. 92: " ++
  (if lebanese then "3 % (Lebanese buyer)" else "5 % (non-Lebanese buyer)")

def transfers : Family :=
  { name := "4300 رسم الانتقال; 4400 رسم الفراغ", covers := [.estate, .transactions],
    run := fun _ g _ =>
      let (inh43, inhNet) := withArt43 "inheritance (art. 43)" (g.transfers.filter (·.kind == .inheritance))
      let (gift43, giftNet) := withArt43 "gift (art. 43)" (g.transfers.filter (·.kind == .gift))
      inh43
      ++ intiqal.charges inhNet
        "DL 146/1959 table (Budget Law 324/2024 art. 50), art. 9(5) (Decree 56/2025 art. 23)"
      ++ gift43
      ++ hiba.charges giftNet
        "DL 146/1959 table (Budget Law 324/2024 art. 50), art. 16 (Decree 56/2025 art. 24: exempt 96 m / 6 bn charity)"
      ++ (let leb := g.entity == .company || lbNationality g == "national"
          (rasmFaragh leb).charges g.purchases (rasmFaraghStatute leb)) }

def transfersUnsupported (g : CanonGlobal) : List String :=
  (if g.transfers.any (·.kind == .inheritance) then
    ["inheritance duty: art. 9(5) & art. 43 amounts (Decree 56/2025 arts. 23, 26 & 2026 Budget Law 40/2026 art. 45) used, incl. minor child heir add-on (LBP 96 m/yr under 18); art. 9(5) add-ons for disabled child or heir with dependent spouse/children not computed"] else [])
  ++ (if g.transfers.any (·.kind == .gift) then
    ["gift duty: art. 16 & art. 43 amounts in force from 13/03/2025 used (Decree 56/2025 arts. 24, 26)"] else [])
  ++ (if g.entity == .company && g.purchases.any (fun p => (rasmFaragh true).kinds.contains p.kind) then
       ["4400 رسم الفراغ: company buyer charged at the Lebanese rate (3 %); a non-Lebanese company pays 5 % (nationality of a company not an input)"] else [])

-- Progressive schedule guards (net shares)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard intiqal.tax { kind := .inheritance, value := 4200000000, relation := .child } == 54000000
#guard intiqal.tax { kind := .inheritance, value := 3080000000, relation := .unrelated } == 456000000
#guard intiqal.tax { kind := .inheritance, value := 2400000000, relation := .spouse } == 0
-- Art. 9(5) minor child add-on: 10-year-old child -> 2,400 m + 8 x 96 m = 3,168 m exempt; share 4,168 m -> taxable 1,000 m x 3 % = 30 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard intiqal.tax { kind := .inheritance, value := 4168000000, relation := .child, recipientAge := 10 } == 30000000
#guard intiqal.tax { kind := .inheritance, value := 3168000000, relation := .child, recipientAge := 10 } == 0

-- Art. 43 flat 0.5 % duty guards: <= 2.4 bn -> 0; 4.2 bn -> 9 m flat + net share 4,191 m (taxable 1,791 m x 3 % = 53.73 m)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (withArt43 "inh" [{ kind := .inheritance, value := 2400000000, relation := .child }]).1.isEmpty
#guard (withArt43 "inh" [{ kind := .inheritance, value := 4200000000, relation := .child }]).1.map (·.due) == [9000000]
#guard (withArt43 "inh" [{ kind := .inheritance, value := 4200000000, relation := .child }]).2.map (·.value) == [4191000000]

-- Gift guards: 1,896 m (below 2.4 bn -> no art. 43; 96 m exempt, 1,800 m x 3 % = 54 m)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hiba.tax { kind := .gift, value := 1896000000, relation := .child } == 54000000
#guard hiba.tax { kind := .gift, value := 6000000000, relation := .charity } == 0
#guard hiba.tax { kind := .gift, value := 7800000000, relation := .charity } == 288000000

-- Land transfer fee guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (rasmFaragh true).amount { kind := .home, price := 10000000000, assessed := 12000000000 } == 360000000
#guard (rasmFaragh false).amount { kind := .land, price := 5000000000 } == 250000000

end LbGlobal
