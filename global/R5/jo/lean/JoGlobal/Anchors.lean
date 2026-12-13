import JoGlobal.Consumption
import JoGlobal.Social
import JoGlobal.Transfers
import JoGlobal.Y2026.Pit
import JoGlobal.Y2026.Social

/-!
# JoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jo_ssc_ceiling2026.html (sha256 3525d7808153852f, offset 301), in force: Social Security Corporation (ssc.gov.jo) statement: the maximum insurable wage for 2026 is JOD 3,733 a month (SSL art. 2 / 90 indexation): "الضمان: (3733) ديناراً الحد الأعلى للأجر المشمول بأحكام القانون الذي تُحتسب الاشتراكات على أساسه و(623) ديناراً سقف بدل التعطل لعام 2026". Reviewed. -/
theorem anchor_JoGlobal_Y2026_joCap26 : JoGlobal.Y2026.joCap26 = 12 * 3733 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jo_ssl_en_2025.txt (sha256 3fcd7f83caf54dd6, offset 60550), in force: Social Security Law No. 1 of 2014 as amended (English consolidation 2025, law/jo_ssl_en_2025): art. 48 (b) employee 1 % unemployment, art. 59 (a) (2) employee 6.5 % old-age = 7.5 %; ceiling JOD 3,733 a month for 2026 (SSC statement, law/jo_ssc_ceiling2026.html): "Article (48) The Unemployment Insurance shall be financed from the following sources: a. Monthly contributions paid by the firm at the rate of (0.5%) of the insured’s wages. b. Monthly contributions deducted by the firm at the rate of (1%) of the insured’s wages. c. Interest and fines imposed due to noncompliance with the provisions of this Insurance. d. Any contribution paid by the State Treasury". Reviewed. -/
theorem anchor_JoGlobal_Y2026_Pit_ssc2026 : JoGlobal.Y2026.Pit.ssc2026.sched = TaxKernel.Schedule.flat (650 + 100) ∧ JoGlobal.Y2026.Pit.ssc2026.ceiling = 12 * 3733 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jo_gst_law_en_2023.txt (sha256 e8c6c6185f5607a4, offset 10722), in force: in force 2026: General Sales Tax Law No. 6 of 1994 as amended, English text 2023 (istd.gov.jo, held in law/), art. 6(a): general tax 16 %; no later rate change known. Checked: standard rate 1600 bp. Not checked here: classOf mapping (tables 1-3): "A general tax shall be charged under this Law at the rate of 16 per cent". Reviewed. -/
theorem anchor_O2_JoGlobal_vat_doc : True := trivial
-- provenance: statute (GST Law 6/1994 art. 6(a), 16 %)
#guard JoGlobal.vat.standard == 1600

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jo_fees_table_2023.txt (sha256 bd736ddf748e8ea2, offset 779), in force: in force 2026: Land Registration Fees Table 2023 annexed to Law 26/1958 (Official Gazette 5847, p. 1181, effective 31/3/2023), item 1(ج) sale: 3 % of the assessed value, minimum 20 dinars per buyer. Checks: 1,234,500 x 3 % = 37,035; 600 x 3 % = 18 < 20 -> 20. Not modelled: 1(أ)/(ب) 0.5 % sales between relatives/partners: "ث سنوات‬ ‫عن كل مشتر‬ ‫‪20‬‬ ‫تستوفى نسبة ثالثة بالمئة (‪ )%3‬من القيمة المقدرة‪.‬‬ ‫ج‪ -‬". Reviewed. -/
theorem anchor_O2_JoGlobal_regFee_doc : True := trivial
-- provenance: statute (Land Registration Fees Table 2023 item 1(ج), 3 %, minimum 20 JOD)
#guard JoGlobal.regFee 1234500 == 37035 && JoGlobal.regFee 600 == 20

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jo_reg45_2024.txt (sha256 1e9ecb39c44b1fdf, offset 1284), in force: in force 2026: Regulation No. 45 of 2024 (ssc.gov.jo, in force from 1/8/2024), art. 2(a): small firm <= 25 workers, medium 26-50; art. 3: reduction 40 % small, 20 % medium. Checks: 25 -> 4000 bp, 26 -> 2000, 50 -> 2000, 51 -> 0. Conditions art. 4 (Jordanian, under 30, first coverage, private sector) are input flags / age test in joRate: "شـأة بنـاء عـى طلبهـا وعـى النحـو التـايل ) للمنشأة الصغرة. %40( أ. بنسبة ) للمنشأة املتوسطة.%20 ( ب. بنس". Reviewed. -/
theorem anchor_O2_JoGlobal_joReductionBp_doc : True := trivial
-- provenance: statute (Regulation 45/2024 arts. 2-3)
#guard JoGlobal.joReductionBp 25 == 4000 && JoGlobal.joReductionBp 26 == 2000 && JoGlobal.joReductionBp 50 == 2000 && JoGlobal.joReductionBp 51 == 0
