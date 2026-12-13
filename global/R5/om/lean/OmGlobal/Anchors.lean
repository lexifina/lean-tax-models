import OmGlobal.Consumption
import OmGlobal.CxeConcepts
import OmGlobal.Property
import OmGlobal.Social
import OmGlobal.Transfers
import OmGlobal.Y2026.Model

/-!
# OmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/om_rd2017009.txt (sha256 c9d3b96bf927ed5e, offset 8836), in force: Royal Decree 9/2017 amending the Income Tax Law (RD 28/2009), art. 112 as replaced: 15 % of the taxable income of an establishment; point 100 000: "المادة (١١٢) “يكون حساب الضريبة المنصوص عليها في هذا الباب بتطبيق معدل (١٥٪) خمسة عشر بالمائة من الدخل الخاضع للضريبة لأي مؤسسة أو شركة عمانية أو منشأة مستقرة عن أي سنة ضريبية". Reviewed. -/
theorem anchor_OmGlobal_Y2026_establishmentTax : OmGlobal.Y2026.establishmentTax 100000 = 15 * 100000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mjla_rd52_2023.txt (sha256 3a133700a9569d31, offset 28647), in force: Social Protection Law (RD 52/2023, in force 1.1.2024) art. 37: childhood benefit OMR 10 a month per child (x 12 a year): "املــادة ( ‪) 37‬‬ ‫ت�ستحق منفعة الطفولة بواقع (‪ )10‬ع�شرة رياالت عمانية �شهريا لكل طفل". Reviewed. -/
theorem anchor_OmGlobal_Y2026_childhoodBenefitAnnualPerChild26 : OmGlobal.Y2026.childhoodBenefitAnnualPerChild26 = 10 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mjla_rd52_2023.txt (sha256 3a133700a9569d31, offset 34889), in force: Social Protection Law (RD 52/2023, OG 1503, in force 1.1.2024; in force 2026) art. 52: contribution wage ceiling for the old age, disability and death and the work injury branches OMR 3,000 a month (x 12 = 36,000 a year): "العدد (‪)1503‬‬ ‫املــادة ( ‪) 52‬‬ ‫يكون �سقف �أجر اال�شرتاك لفرع ت�أمني كبار ال�سن والعجز والوفاة ولفرع ت�أمني �إ�صابات‬ ‫العمل واألأمرا�ض املهنية (‪ )3000‬ثالثة �آالف ريال عماين �شهريا‪ ،‬ويج". Reviewed. -/
-- provenance: statute (RD 52/2023 art. 52 (3000) a month)
theorem anchor_OmGlobal_omCap_o6 : OmGlobal.omCap = 3000 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mjla_rd52_2023.txt (sha256 3a133700a9569d31, offset 44491), in force: Social Protection Law (RD 52/2023, in force 2026) art. 70(1) employer 11 %; art. 90 employer 1 % ("بواقع (‪ )%1‬واحد فـي املائة من �أجر امل�ؤمن عليه"); art. 116(1) employer 0.5 %; art. 128 maternity employer 1 %: capped rate 11+1 = 12 %, uncapped 0.5+1 = 1.5 %. Sick-leave branch art. 123 (1 %) from 19.7.2026 is modelled separately in Y2026.sickLeave26. Conditions: Omani nationals (modelled via nationality); non-Omani savings scheme art. 139 not modelled.: "لى النحو اآلآتي‪:‬‬ ‫‪-30-‬‬ ‫اجلريدة الر�سمية العدد (‪)1503‬‬ ‫ ‪1‬احل�صة التي تلتزم جهة العمل ب�سدادها لل�صندوق بواقع (‪� )%11‬أحد ع�شر فـي املائة‬‫من األأجر ال�شهري للم�ؤمن عليه". Reviewed. -/
-- provenance: statute (RD 52/2023 arts 70(1) 11 %, 90 1 %, 116(1) 0.5 %, 128 1 %)
theorem anchor_OmGlobal_social_o6 : OmGlobal.employerCappedBp = (11 + 1) * 100 ∧ OmGlobal.employerUncappedBp = 5 * 10 + 1 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/om_vat.html.txt (sha256 8447f5dfd84a11f2, offset 17398), in force: VAT Law (RD 121/2020, qanoon.om, in force 16.4.2021; unchanged for 2026) art. 28: standard rate 5 % of the taxable value: "٦) مع مراعاة أحكام المواد (٥١، ٥٢، ٥٣) من هذا القانون، تفرض الضريبة على استيراد وتوريد السلع أو الخدمات الخاضعة للضريبة بواقع (٥%) خمسة بالمائة من القيمة الخاضعة للضريبة. المادة (٣". Reviewed. -/
-- provenance: statute (RD 121/2020 art. 28 (٥%))
theorem anchor_OmGlobal_vat_o6 : OmGlobal.vat.standard = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qanoon_mof20190112_20250327.txt (sha256 8d7cf621fc3c415b, offset 2478), in force: MD 112/2019 art. 2 table (qanoon.om, consolidated 27.3.2025; in force 2026): tobacco 100, alcoholic drinks 100, energy drinks 100, carbonated drinks 50 %; sweetened drinks 50 % added by MD 34/2020 art. 3 (law/qanoon_ta20200034_20250720.txt: "المشروبات المحلاة ٥٠", from 1.10.2020). Pork (100 %) has no model good: not modelled.: "تقائية التي تفرض عليها الضريبة، وفئتها، وفق الجدول الآتي: أنواع السلع الانتقائية فئة الضريبة بالنسبة المئوية التبغ ومنتجاته ١٠٠ لحوم الخنزير ١٠٠ المشروبات الكحولية ١٠٠ مشروبات الطاقة ١٠٠ المشروبات الغازية ٥٠ المادة الثالثة لا تعتب". Reviewed. -/
-- provenance: statute (MD 112/2019 art. 2 table; MD 34/2020 art. 3)
theorem anchor_OmGlobal_excise_o6 : OmGlobal.excise.map (·.adValoremBp) = [50 * 100, 50 * 100, 100 * 100, 100 * 100, 100 * 100, 100 * 100, 100 * 100, 100 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/om_mm_rentcontract_20261212.txt (sha256 446e8c539b2c7b19, offset 492), in force: Muscat Municipality (sub-national: Muscat Governorate, Oman) official page on lease contract registration fees, fetched live 2026-12-12 (page 'آخر تحديث :07/12/2026'): fee = (monthly rent x term) x 3 %, worked example (100*12)*0.03 = 36. In force 2026.: "سيتم حساب قيمة رسوم عقود الإيجار كالتالي: (قيمة الإيجار الشهري × مدة العقد ) × 3%. مثال : اذا كان الايجار الشهرى 100 لمدة سنة (100 * 12 شهرا ) * 0.03 =36". Reviewed. -/
-- provenance: statute (Muscat Municipality official page, 3 % with example 36)
theorem anchor_OmGlobal_leaseFee_o6 : OmGlobal.leaseFee (100 * 12) = 36 ∧ OmGlobal.leaseFee 1234567 = 1234567 * 3 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/om_md570_2025.txt (sha256 842415d1694ae420, offset 16030), in force: MD 570/2025 (Ministry of Housing and Urban Planning regulation of fees, in force the day after publication, Jan 2025; in force 2026) annex 7 item 1: registration of sale and gift contracts from third parties 3 % of the property value. Items 2-4 (1 %, 1 %, 0.5 %) for transfers to own companies, funds, Islamic banks: not modelled.: "م بالريال العماني ١ تسجيل عقود البيع والهبة من الغير، ومن الأقارب من غير الدرجة الأولى (٣٪) ثلاثة بالمائة من قيمة العقار ٢ تسجيل ع". Reviewed. -/
-- provenance: statute (MD 570/2025 annex 7 item 1 (٣٪))
theorem anchor_OmGlobal_registration_o6 : OmGlobal.registration.sched.bands.map (fun b => (b.lo, b.rate)) = [(0, 3 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/om_itl.html.txt (sha256 59385265f4110c93, offset 53625), in force: Income Tax Law (RD 28/2009, qanoon.om consolidated; in force 2026) art. 115(1) resident-company dividends exempt (full, 100 %), art. 115(2) gains on securities listed on the Muscat market exempt; art. 55(10) donations capped at "خمسة بالمائة من الدخل الإجمالي" (5 %). Condition 'gross income' read as turnover (modelled approximation).: "يعفى من الضريبة عند تحديد الدخل الخاضع للضريبة عن أية سنة ضريبية ما يأتي: ١- توزيعات الأرباح التي تحصل عليها المؤسسة أو الشركة العمانية أو المنشأة المستقرة عما تملكه من أسهم أو حصص أو مساهمة في رأس مال أية شركة عمانية. ٢- الأرباح أو المكاسب من التصرف في الأوراق المالية المقيدة في سوق مسقط للأوراق المالية. الفرع الثاني الأنشطة ال". Reviewed. -/
-- provenance: statute (RD 28/2009 arts 115(1),(2), 55(10))
theorem anchor_OmGlobal_CxeConcepts_params26_o6 : (OmGlobal.CxeConcepts.params26.div.map (·.tiers)) = some [(0, -1, 0, 100 * 100)] ∧ (OmGlobal.CxeConcepts.params26.gain.map (·.listedTiers)) = some [(0, -1, 0, 100 * 100)] ∧ (OmGlobal.CxeConcepts.params26.don.map (·.capTurnoverBp)) = some (5 * 100) := by decide
