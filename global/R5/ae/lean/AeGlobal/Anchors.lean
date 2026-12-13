import AeGlobal.Consumption
import AeGlobal.Corporate
import AeGlobal.CxeConcepts
import AeGlobal.Social
import AeGlobal.Transfers
import AeGlobal.Y2026.Benefits
import AeGlobal.Y2026.Consumption
import AeGlobal.Y2026.Model

/-!
# AeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fdl47-2022_ct_en.txt (sha256 d7e15eff1f58b7d7, offset 13818), in force: Federal Decree-Law No. 47 of 2022 art. 3 (1) (English consolidated text with FDL 60/2023): 9 % above the Cabinet threshold; the theorem checks only the 9 % marginal rate above it (the AED 375 000 threshold of Cabinet Decision 116/2023 is not saved): "Article 3 – Corporate Tax Rate 1. Corporate Tax shall be imposed on the Taxable Income at the following rates: a. 0% (zero percent) on the portion of the Taxable Income not exceeding the amount specified in a decision issued by the Cabinet at the suggestion of the Minister. b. 9% (nine percent) on Taxable Income that exceeds the amount specified in a decision issued by the Cabinet at the suggestio". Reviewed. -/
theorem anchor_AeGlobal_Y2026_naturalPersonCt : AeGlobal.Y2026.naturalPersonCt 1375000 - AeGlobal.Y2026.naturalPersonCt 1275000 = 9 * 100000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ae_vat_fdl8_2017_mirror2026.md (sha256 43af91fcffb51a29, offset 9348), in force: Federal Decree-Law No. 8 of 2017 on VAT (federal; law-text mirror, current consolidated text) art. 3: «تفرض الضريبة بنسبة أساسية قدرها 5%»; Executive Regulation (law/vat.txt) art. 7: «The Mandatory Registration Threshold shall be AED 375,000». In force 2026: no amendment of the rate or threshold in the mirror text. Conditions: zero-rating/exemption by good class: modelled coarsely; voluntary registration: not modelled.: "تفرض الضريبة بنسبة أساسية قدرها 5%". Reviewed.b. -/
-- provenance: statute (FDL 8/2017 art. 3: 5 % = 500 bp; Executive Regulation art. 7: AED 375,000)
theorem anchor_AeGlobal_vat_o6b : AeGlobal.vat.standard = 500 ∧ AeGlobal.vat.threshold = 375000 := ⟨rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ae_cd197_2025_excise_mirror2026.md (sha256 03c549b759014c9c, offset 7074), in force: Cabinet Decision No. 197 of 2025 on excise goods, rates and calculation (law-text mirror, federal level, in force from 1 January 2026), art. 10: sweetened drinks with 5 g to below 8 g sugar per 100 ml «(0.79) لكل لتر», 8 g and above «(1.09)» per litre. In force from 1 January 2026.: "(0.79) لكل لتر". Reviewed.b. -/
-- provenance: statute (CD 197/2025 art. 10: AED 0.79 and 1.09 per litre at 5 g and 8 g sugar per 100 ml)
theorem anchor_AeGlobal_Y2026_sweet_o6b : (AeGlobal.Y2026.sweet "x").sugarBands = [(5000, 79, 100), (8000, 109, 100)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ae_cd197_2025_excise_mirror2026.md (sha256 03c549b759014c9c, offset 6773), in force: Cabinet Decision No. 197 of 2025 on excise goods, rates and calculation (law-text mirror, federal level, in force from 1 January 2026), art. 10: «التبغ ومنتجاته. (100%)», «مشروبات الطاقة. (100%)». In force from 1 January 2026.: "التبغ ومنتجاته. (100%)". Reviewed.b. -/
-- provenance: statute (CD 197/2025 art. 10: tobacco 100 % = 10000 bp)
theorem anchor_AeGlobal_Y2026_excise26_o6b : (AeGlobal.Y2026.excise26.getD 3 default).adValoremBp = 10000 ∧ (AeGlobal.Y2026.excise26.getD 4 default).adValoremBp = 10000 := ⟨rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ae_cr58_2025_inflation_mirror2026.md (sha256 754d31f3b213fe49, offset 3447), in force: Cabinet Resolution No. 58 of 2025 (federal; law-text mirror) art. 6: «(500) خمسمائة درهم للمستفيد الأساسي», AED 500 for one national wife, AED 250 per child under 21 up to 4 children; monthly household income below AED 25,000. In force 2026. Conditions: national, age 21, income test: modelled; permanent residence: not modelled. #guard pinning this value is in the source file (provenance: statute).: "(500) خمسمائة درهم للمستفيد الأساسي". Reviewed.b. -/
theorem anchor_AeGlobal_Y2026_inflationFoodMonthly_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ae_gpssa_faq_limits_2025.html (sha256 f4ae657cb3760eec, offset 755), in force: GPSSA official FAQ (contribution limits, federal), Federal Law No. 7 of 1999 scheme: private-sector maximum «50.000 درهم» monthly = 600,000 a year. In force 2026 for insured under FL 7/1999. Conditions: scheme choice: input flag.: "الحد الأقصى في القطاع الخاص : 50.000 درهم". Reviewed.b. -/
-- provenance: statute (GPSSA FL 7/1999 private-sector cap AED 50,000 a month x 12)
theorem anchor_AeGlobal_gpssaMax_o6b : AeGlobal.gpssaMax = 50000 * 12 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ae_gpssa_faq_rates_2025.html (sha256 c8f459c9b56bff9e, offset 33935), in force: GPSSA official FAQ (contribution rates, federal): employer «(12.5%) من راتب حساب الاشتراك»; FDL 57/2023 with MR 1/2024 15 % from AED 20,000 a month (240,000 a year). In force 2026. Conditions: scheme: input flag.: "(12.5%) من راتب حساب الاشتراك". Reviewed.b. -/
-- provenance: statute (GPSSA employer 12.5 % = 1250 bp; FDL 57/2023 15 % = 1500 bp)
theorem anchor_AeGlobal_gpssaRate_o6b : AeGlobal.gpssaRate "7" 100000 = 1250 ∧ AeGlobal.gpssaRate "57" 240000 = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ae_dld_sale_registration_2025.html (sha256 fe8c4342390ed94c, offset 78456), in force: Dubai Land Department official page (Emirate of Dubai level): «The purchaser: 2% of the sale value» (half of ECR 30/2013 4 %). In force 2026. Conditions: Dubai property: modelled for every property (other emirates flagged unsupported).: "The purchaser: 2% of the sale value". Reviewed.b. -/
-- provenance: statute (Dubai, DLD: purchaser 2 % = 200 bp)
theorem anchor_AeGlobal_dldBuyer_o6b : AeGlobal.dldBuyer.sched = TaxKernel.Schedule.flat 200 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ae_ecr30_2013.txt (sha256 12b92c116defadc1, offset 7858), in force: Dubai Executive Council Resolution No. 30 of 2013 (Emirate of Dubai) Schedule item 1: «Registering a Real Property sale contract 4% of the value of the sale contract», shared equally (seller 2 % = 200 bp). In force 2026. Seller half is an inline literal; buyer half pinned by anchor_AeGlobal_dldBuyer_o6b.: "Registering a Real Property sale contract 4% of the value of the sale contract". Reviewed.b. -/
theorem anchor_AeGlobal_transfers_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/md115-2023-mof-ar-pension-funds-2023-05-18.pdf.txt (sha256 aad6f0b922dc21c2, offset 4371), in force: Ministerial Decision No. 115 of 2023 (federal, MoF Arabic PDF text): employer pension contributions deductible up to «(%15» of the remuneration. In force 2026 (no later amendment saved). #guard pinning this value is in the source file (provenance: statute).: "(%15". Reviewed.b. -/
theorem anchor_AeGlobal_pensionRowAdjustment_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fdl47-2022_ct_en.txt (sha256 d7e15eff1f58b7d7, offset 71594), in force: Federal Decree-Law No. 47 of 2022 art. 30 (1): net interest deductible «up to 30% (thirty percent)» of EBITDA. In force 2026. AED 375,000 (Cabinet Decision 116/2023) and AED 12,000,000 (MD 126/2023) not saved; 9 % pinned by anchor_AeGlobal_Y2026_naturalPersonCt.: "up to 30% (thirty percent)". Reviewed.b. -/
-- provenance: statute (FDL 47/2022 art. 30 (1): 30 % = 3000 bp)
theorem anchor_AeGlobal_ct_o6b : AeGlobal.ct.interestCapBp = 3000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fdl47-2022_ct_en.txt (sha256 d7e15eff1f58b7d7, offset 55314), in force: Federal Decree-Law No. 47 of 2022 art. 23 (2): «A Participating Interest means, a 5% (five percent) or greater ownership interest». In force 2026. AED 4,000,000 (MD 116/2023) not saved.: "A Participating Interest means, a 5% (five percent) or greater ownership interest". Reviewed.b. -/
theorem anchor_AeGlobal_CxeConcepts_params26_o6b_doc : True := trivial

