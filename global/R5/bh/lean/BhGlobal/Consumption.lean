import BhGlobal.Sub
import TaxKernel.Global2
import R5Common
import TaxKernel.WellFormed
import BhGlobal.FamilyIds

/-!
# Bahrain 2025: VAT (5111); excise tax (5121)

Source: official LLOC Arabic consolidation of VAT Law DL 48/2018 as amended by Law 33/2021, fetched 2026-11-26; `law/L4818.docx`, https://www.lloc.gov.bh/FullAr/L4818.docx, SHA-256 9848a74ecd7b45aee0ebfb745c9c9f98505d704574eda4f94ebd07de8e00bd81; extracted text `law/L4818.docx.txt`, SHA-256 d039df94ff03bfa760be119137823b827efce25333653457424378ab51a2f155.
* 2025 basic rate: art. 3 as replaced by Law 33/2021 art. 3: "تُفرَض الضريبة بنسبة أساسية مقدارها (10%) من قيمة التوريد أو الاستيراد ما لم يرد نص خاص في هذا القانون بالإعفاء من الضريبة أو فرْضِها بنسبة الصفر بالمائة".
* Commencement: Law 33/2021 art. 5: "يُعمل بأحكام المادة الثالثة من هذا القانون اعتباراً من أول يناير 2022"; effective 2022-01-01, so the 10% standard rate applies in 2025.
* art. 53 zero rate: 4 preventive and basic health care; 5 medicines and medical equipment; 12 nursery, pre-basic,
  basic, secondary and higher education; 13 the local transport sector; 14 oil, oil derivatives and gas; 15 the basic
  foods listed in item (first) of art. 31 of the GCC Agreement (the list is not in the Law: all food zero-rated here
  and flagged).
* art. 54 financial services exempt; art. 55 supplies of bare land and buildings (sale and lease) exempt.
* The mandatory registration threshold is in the Executive Regulation (not read): not applied.
Excise: Law No. 40 of 2017 regarding the Excise Tax, LLOC English text "including amendments thereto", published May
2024 (`law/FullEn_K4017.docx`), art. 3: "1-Tobacco (100%) 2-Soft Drinks (50%) 3-Energy Drinks (100%)"; base per the
GCC Unified Excise Tax Agreement (Law 39/2017) and Executive Regulation (Minister of Finance Decision 17/2017, OG 3346
of 28/12/2017, `law/og3346_20171228_excise_reg17_2017.pdf`) art. 4(d): the value is the retail price (or the standard
price, if higher) "مخصوماً منه الضرائب المشمولة فيها": the price before excise and VAT (`beforeTax`).
Sweetened drinks: Bahrain taxes none outside art. 3. The Regulation's art. 1 defines only التبغ, المشروبات الغازية
("أية مشروبات تحتوي على الغاز باستثناء المياه الغازية غير المنكهة") and مشروبات الطاقة; the 2024 consolidation of the Law
keeps three items; NBR's executive summary (June 2020, `law/nbr_excise_summary_202006.pdf`) lists the same three, and its
decisions page (archived 2023-07-02) lists only tax-stamp decisions. Non-carbonated sweetened drinks bear no excise.
**2025 (pass 3r re-cite).** NBR excise FAQ as served on 16/02/2025 (nbr.gov.bh/excise_faqs, an archived copy;
`law/bh_nbr_excise_faq_2025.html`), q. 1.3 "ما هي السلع التي تشملها الانتقائية وكم تبلغ نسبة كل منها؟": "المشروبات الغازية –
بنسبة 50% / مشروبات الطاقة – بنسبة 100% / التبغ ومشتقاته – بنسبة 100%"; q. 1.6 lists as the legislation Law 39/2017, Law
40/2017 and Decision 17/2017 only (no amending law): the three rates applied all of 2025. Grade B.
-/

namespace BhGlobal
open TaxKernel TaxKernel.Global R5Common

def vat : Vat :=
  { name := "ضريبة القيمة المضافة", standard := 1000,
    classOf := fun g => match g with
      | .health | .medicines | .education | .transport | .petrol | .diesel | .gas | .food => .zero
      | .financial | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def exciseOf (good : Good) (sub : String) (bp : Int) (what : String) : ExciseRule :=
  { good, sub, name := "الضريبة الانتقائية", adValoremBp := bp, valueBase := .beforeTax, vatBp := 1000,
    statute := s!"Law 40/2017 art. 3: {what}" }

def excise : List ExciseRule :=
  [exciseOf .nonAlcoholic "softDrinks" 5000 "soft drinks 50 %", exciseOf .nonAlcoholic "energyDrinks" 10000 "energy drinks 100 %",
   exciseOf .cigarettes "" 10000 "tobacco 100 %", exciseOf .tobaccoOther "" 10000 "tobacco 100 %"]


/-- Law40/2017 arts3,16(a), https://www.lloc.gov.bh/Legislation/HTM/K4017;
Decision17/2017 art4(d), OG3346 of28Dec2017. Dated NBR FAQ16Feb2025
confirms the same rate and instruments. statutoryExciseValue supplies the
legally established higher retail/reference value excluding all taxes.
certifiedDiplomaticExemption certifies eligible accredited status, reciprocity
and all regulatory procedures. Documentary eligibility is supplied, not inferred.
Official current Arabic Law40/2017 read26November2026: art3 «التبغ بنسبة (100%)»;
art16(a) «بشرط المعاملة بالمثل». Neither provision is an annually indexed amount.
Both2025/2026 require the legally established value or fully certified eligibility.
The generated2026family retains its broader regulatory-continuation uncertainty note. -/
def tobaccoQualified (g : CanonGlobal) (s : Spend) : Bool :=
  (g.year == 2025 || g.year == 2026) && s.amount >= 0 && (s.good == .cigarettes || s.good == .tobaccoOther)

def exciseCharges2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    if BhGlobal.BhSub.ofText x.sub == BhGlobal.BhSub.«statutoryExciseValue» || BhGlobal.BhSub.ofText x.sub == BhGlobal.BhSub.«certifiedDiplomaticExemption» then
      if tobaccoQualified g s then
        [charge .excise (if g.year == 2026 then "الضريبة الانتقائية (tobacco statutory value)" else "Tobacco excise") s.amount id
          (fun v => if BhGlobal.BhSub.ofText x.sub == BhGlobal.BhSub.«certifiedDiplomaticExemption» then 0 else v)
          (event := "release for consumption") (bearer := .consumer)
          (statute := "Law40/2017arts3,16(a);Decision17/2017art4(d):100percent statutory tobacco value;certified reciprocal diplomatic exemption;https://www.lloc.gov.bh/Legislation/HTM/K4017")]
      else []
    else (excise.filter (fun e => e.appliesTo g.year s x)).map (fun e => e.toCharge g.year s x)

def consumption : Family :=
  { name := "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية", id := some BhGlobal.FamilyIds.fam51115121, covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [vat.basketCharge g.consumption "DL 48/2018 art. 3 as amended by Law 33/2021 (10 %); art. 53 (zero), 54, 55 (exempt)"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company "DL 48/2018 art. 3, 53-55"] else [])
      ++ exciseCharges2025 g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if (consumptionX g).any (fun (s,x) =>
      (BhGlobal.BhSub.ofText x.sub == BhGlobal.BhSub.«statutoryExciseValue» || BhGlobal.BhSub.ofText x.sub == BhGlobal.BhSub.«certifiedDiplomaticExemption») && !tobaccoQualified g s) then
    [if g.year == 2026 then "5121 grade C: declared statutory value or diplomatic eligibility requires2026, nonnegative value and tobacco classification" else "5121 grade C: declared statutory value or diplomatic eligibility requires2025, nonnegative value and tobacco classification"] else []) ++
  (if g.consumption.any (·.good == .food) then ["VAT: only the basic foods of the GCC Agreement art. 31 list are zero-rated; all food taken as zero-rated"] else [])
  ++ (if g.entity == .company then ["VAT registration threshold (Executive Regulation) not applied"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && BhGlobal.BhSub.ofText x.sub == BhGlobal.BhSub.unstated) then
    ["excise: nonAlcoholic lines without sub (softDrinks/energyDrinks): no excise applied"] else [])
  ++ (if (consumptionX g).any (fun (s,x) => (s.good == .cigarettes || s.good == .tobaccoOther) && BhGlobal.BhSub.ofText x.sub != BhGlobal.BhSub.«statutoryExciseValue» && BhGlobal.BhSub.ofText x.sub != BhGlobal.BhSub.«certifiedDiplomaticExemption» && BhGlobal.BhSub.ofText x.sub != BhGlobal.BhSub.«retailAtOrAboveReference») then
    ["tobacco excise: the published retail price floor not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11000 } == 1000
#guard vat.embedded { good := .medicines, amount := 11000 } == 0

-- 100 % on the price before excise and VAT: 210 = 100 + 100 + 10 % VAT
-- non-carbonated sweetened drinks: no rule in the list (Law 40/2017 art. 3)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise.filter (·.sub == "sweetenedDrinks")).isEmpty
#guard (excise.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 220 } { sub := "energyDrinks" } == 100

end BhGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/L4818.docx.txt: "لفقرة الأولى من المادة (3) من قانون ضريبة القيمة المضافة الصادر بالمرسوم بقانون رقم (48) لسنة 2018، النص الآتي: 'تُفرَض الضريبة بنسبة أساسية مقدارها (10%) من قيمة التوريد أو الاستيراد ما لم", quoted): standard rate 10 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 100,000, and a tax-inclusive price of 1,100,000 holds 100,000
#guard BhGlobal.vat.outputTax [{ good := .other, net := 1000000 }] == 100000
#guard BhGlobal.vat.embedded { good := .other, amount := 1100000 } == 100000
-- B3 statute tests: end
