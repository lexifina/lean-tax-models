import QaGlobal.Sub
import TaxKernel.Global2

/-!
# Qatar 2025: no VAT (5111, cited absence); excise tax (5121)

* VAT: Qatar has enacted no value added tax law. The Ministry of Justice legislation database (Al Meezan, the source of
  `law/qa_excise_25_2018.json` and of the 1.x model's Income Tax Law 24/2018 and Social Insurance Law 1/2022) holds the
  Excise Tax Law 25/2018 and the Income Tax Law 24/2018 as Qatar's tax acts; no VAT act (searched by the R5 builder
  and the registry reviewer, 2026-11-21). The GCC Common VAT Agreement binds only once a member enacts its own law.
* Excise: Law No. 25 of 2018 on Excise Tax as published in the Official Gazette No. 1 of 2019 (17/01/2019, pp. 35-55,
  MoJ scan `law/qa_og_2019_01_law25_2018.pdf`), in force from 2019-01-01:
  - art. 4 (2018 wording, p. 38): "تحدد قيمة السلع الانتقائية الواجب الإقرار عنها ، والتي تفرض عليها الضريبة ، بسعر
    بيع التجزئة المصرح عنه من قبل المنتج أو المستورد لهذه السلع أو وفق قائمة الأسعار المعيارية ... أيهما أعلى";
  - "جدول السلع الانتقائية" (p. 55; same table as Al Meezan attachment 16834): التبغ ومشتقاته 100 %، المشروبات الغازية
    50 %، مشروبات الطاقة 100 %، السلع ذات الطبيعة الخاصة 100 %.
  The MoJ record (API, read 2026-11-21) marks articles 2, 4, 22, 26 and 28 and the tables amended only with effect
  from 2026-07-07 (Law 2/2026: Tables (1)-(2), sugar bands QAR 0.77 / 1.06 per litre), so the 2018 table governs 2025.
  Value: the retail price before the excise (no VAT in Qatar): `beforeTax`, `vatBp` 0; the standard price list floor
  is not applied. Non-carbonated sweetened drinks are not in the 2018 table (not taxed in 2025).
-/

namespace QaGlobal
open TaxKernel TaxKernel.Global

def consumptionAbsent : List Absent :=
  [{ oecd := .vat, why := "5111: no VAT: Permanent Constitution art. 43 (taxes only by a law; the article is unchanged by the 2024 amendments: lexifina/qatar-law, versions of 9/6/2005 and 6/11/2024); no VAT law in force: the Ministry of Justice legislation API title list (all 9 753 records, pass 3p) has no VAT act (its two 'value added' titles are a tax treaty and a telecoms regulation); tax acts in force: Income Tax Law 24/2018, Excise Tax Law 25/2018. The GCC VAT Agreement binds only once a member enacts its own law. convention R5-3k-G; grade A (gap-closing pass, was B)" },
   { oecd := .salesTax, why := "No general sales tax law (as for VAT)" }]

def exciseOf (good : Good) (sub : String) (bp : Int) (what : String) : ExciseRule :=
  { good, sub, name := "الضريبة الانتقائية", adValoremBp := bp, valueBase := .beforeTax, vatBp := 0,
    statute := s!"Law 25/2018 art. 4 and table (OG 1/2019 p. 55): {what}" }

def excise : List ExciseRule :=
  [exciseOf .cigarettes "" 10000 "التبغ ومشتقاته 100 %", exciseOf .tobaccoOther "" 10000 "التبغ ومشتقاته 100 %",
   exciseOf .nonAlcoholic "softDrinks" 5000 "المشروبات الغازية 50 %",
   exciseOf .nonAlcoholic "energyDrinks" 10000 "مشروبات الطاقة 100 %"]

/-- Law25/2018 articles3-4 and originaltable, OG1/2019pp38/55, visuallyread.
https://www.almeezan.qa/LawPage.aspx?id=7863&language=ar
The explicit article4TaxableValue subtype supplies the established statutoryvalue,
already the higher of the declared retailbase and the ministerialreferencevalue.
No referencepricelist, retail-to-base conversion or specialgoods classification is inferred.
The same tobacco rate and established-value basis apply in2026 under Law2/2026 art1,
Schedule1 (from2026-07-07); official original words and hashes: owners/QA/SOURCES.md. -/
def article4Ready (g : CanonGlobal) (s : Spend) : Bool :=
  (g.year == 2025 || g.year == 2026) && s.amount >= 0 && (s.good == .cigarettes || s.good == .tobaccoOther)

def consumptionChargesWith (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    if QaGlobal.QaSub.ofText x.sub == QaGlobal.QaSub.«article4TaxableValue» then
      if article4Ready g s then
        [charge .excise "الضريبة الانتقائية" s.amount id id
          (event := "taxable release; declared article4 value") (bearer := .consumer)
          (statute := if g.year == 2026 then
            "Law25/2018 arts3-4 and originaltable; from2026-07-07 Law2/2026 art1 and Schedule1: tobaccoandderivatives100% ofestablishedstatutoryvalue; sources/conditions global/owners/QA/SOURCES.md"
            else "Law25/2018 arts3-4,originaltable: tobaccoandderivatives100% ofestablishedstatutoryvalue;OG1/2019pp38/55;https://www.almeezan.qa/LawPage.aspx?id=7863&language=ar")]
      else []
    else (rules.filter (·.appliesTo g.year s x)).map (·.toCharge g.year s x)

def consumptionCharges (g : CanonGlobal) : List Charge := consumptionChargesWith excise g

def consumption : Family :=
  { name := "5121 الضريبة الانتقائية", covers := [.excise],
    run := fun _ g _ => consumptionCharges g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if (consumptionX g).any (fun (s,x) => QaGlobal.QaSub.ofText x.sub == QaGlobal.QaSub.«article4TaxableValue» && !article4Ready g s) then
    ["5121 grade C: declaredarticle4value route requires2025or2026, nonnegativeestablishedvalue andtobaccoclass; othergoods/years unpriced"] else []) ++
  (if (consumptionX g).any (fun (s,x) => (s.good == .cigarettes || s.good == .tobaccoOther) && QaGlobal.QaSub.ofText x.sub != QaGlobal.QaSub.«article4TaxableValue») then
    ["tobacco excise: the standard price list floor (Law 25/2018 art. 4) not applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .spirits || s.good == .beer || s.good == .wine) then
    ["alcohol: 'السلع ذات الطبيعة الخاصة' 100 % (Law 25/2018 table) is not itemised in the law; not computed"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && QaGlobal.QaSub.ofText x.sub == QaGlobal.QaSub.unstated) then
    ["nonAlcoholic lines without sub (softDrinks/energyDrinks): no excise applied"] else [])

/-- Qatar 2026: Law25/2018 arts.4,28 before7July and Law2/2026 art.1
thereafter retain the higher-value rule: "أيهما أعلى". Schedule1 retains
"التبغ ومشتقاته 100%". These notes do not determine the reference minimum,
taxable release, taxpayer or exemption facts. Original Arabic, dated versions,
hashes and conditions: Y26D/sources/qa_article4_20261127.json. -/
def article4Value2026Notes (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  (if (consumptionX g).any (fun (s,x) => QaGlobal.QaSub.ofText x.sub == QaGlobal.QaSub.«article4TaxableValue» && !article4Ready g s) then
    ["5121 Qatar 2026 established value uncomputed: this route requires a nonnegative established statutory value and a tobacco class. Other classes require their applicable schedule and conditions. A missing charge is not an exemption or a zero liability (Law25/2018 arts2-4; Law2/2026 arts1-2)."] else []) ++
  (if (consumptionX g).any (fun (s,x) => (s.good == .cigarettes || s.good == .tobaccoOther) && QaGlobal.QaSub.ofText x.sub != QaGlobal.QaSub.«article4TaxableValue») then
    ["5121 Qatar 2026 tobacco valuation incomplete: the standard price list or interim authority/customs minimum is not applied. Law25/2018 arts4,28 and, from7July2026, Law2/2026 art1 require the higher applicable value. The ordinary price calculation does not establish the statutory value."] else [])

-- 50 % on the price before excise: 150 paid = 100 + 50; 100 % energy drinks: 200 = 100 + 100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise.getD 2 default).dutyOn { good := .nonAlcoholic, amount := 150 } { sub := "softDrinks" } == 50
#guard (excise.getD 3 default).dutyOn { good := .nonAlcoholic, amount := 200 } { sub := "energyDrinks" } == 100
#guard (excise.getD 0 default).dutyOn { good := .cigarettes, amount := 3000 } {} == 1500

end QaGlobal
