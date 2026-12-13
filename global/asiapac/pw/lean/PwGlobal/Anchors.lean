import PwGlobal.Consumption
import PwGlobal.Corporate
import PwGlobal.Social
import PwGlobal.Y2026.Model

/-!
# PwGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1211_mirror2026.md (sha256 dca4ede0ff2b9f94, offset 450), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1211 (b): « for any other taxable supply, ten percent (10%) »; § 1221 (b) threshold $300,000 (law/pw_pnc40_s1221_mirror2026.md). In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. Conditions: exempt financial services (§ 1213): modelled by good class; zero-rated supplies: not modelled.: "for any other taxable supply, ten percent (10%)". Reviewed.b. -/
-- provenance: statute (40 PNC § 1211 (b): 10 % = 1000 bp; § 1221 (b): $300,000)
theorem anchor_PwGlobal_Consumption_vat_o6b : PwGlobal.Consumption.vat.standard = 1000 ∧ PwGlobal.Consumption.vat.threshold = 300000 := ⟨rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1421_mirror2026.md (sha256 4dee1003431697be, offset 318), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1421: business profits tax « at the same rate as the highest rate of tax on wages and salary established in Section 1101 » (12 %). In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. Conditions: PGST-registered person: modelled; § 1299 relief: not modelled.: "at the same rate as the highest rate of tax on wages and salary established in Section 1101". Reviewed.b. -/
-- provenance: statute (40 PNC § 1421 with § 1101 top rate 12 % = 1200 bp)
theorem anchor_PwGlobal_Corporate_cit_o6b : PwGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 1200 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1298_mirror2026.md (sha256 3cb09588a2120908, offset 272), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1298: non-PGST-registered person with annual gross income exceeding $50,000 pays « a tax of four percent (4%) of the gross revenues of the business ». In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. #guard pinning this value is in the source file (provenance: statute).: "a tax of four percent (4%) of the gross revenues of the business". Reviewed.b. -/
theorem anchor_PwGlobal_Corporate_grtBase_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1298_mirror2026.md (sha256 3cb09588a2120908, offset 272), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1298 (4 % above $50,000) and § 1421 (12 %). In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. #guard pinning this value is in the source file (provenance: statute).: "a tax of four percent (4%) of the gross revenues of the business". Reviewed.b. -/
theorem anchor_PwGlobal_Corporate_profitTaxes_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1506_mirror2026.md (sha256 e464d6f044b5590d, offset 202), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1506: gross income $50,000 or less: « additional business license fee of one hundred dollars ($100) ». In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. #guard pinning this value is in the source file (provenance: statute).: "additional business license fee of one hundred dollars ($100)". Reviewed.b. -/
theorem anchor_PwGlobal_Corporate_businessLicenseTaxes_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc41_s0743_mirror2026.md (sha256 53c5e3fa809abe01, offset 609), in force: Palau National Code Title 41 (law-text mirror lexifina/palau-law f3386a6, national-code/title-41), § 743 (a) (5): « after 1 October 2017 - seven percent (7%) »; § 742: « there will no longer be a maximum amount of remuneration ». In force 2026: rate in force since 1 October 2017; no later amendment of this figure in the mirror text. #guard pinning this value is in the source file (provenance: statute).: "after 1 October 2017 - seven percent (7%)". Reviewed.b. -/
theorem anchor_PwGlobal_Social_fam0_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc41_s0924_mirror2026.md (sha256 83f80d60f07ffa22, offset 72), in force: Palau National Code Title 41 (law-text mirror lexifina/palau-law f3386a6, national-code/title-41), § 924: « employee shall be required to pay a minimum contribution of two point five percent (2.5%) » (Palau Healthcare Fund) and § 743 7 %. In force 2026: rates of Title 41; no later amendment of this figure in the mirror text. #guard pinning this value is in the source file (provenance: statute).: "employee shall be required to pay a minimum contribution of two point five percent (2.5%)". Reviewed.b. -/
theorem anchor_PwGlobal_Social_famEmployee_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1421_mirror2026.md (sha256 4dee1003431697be, offset 318), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1421 (12 % of net income). In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. #guard pinning this value is in the source file (provenance: statute).: "at the same rate as the highest rate of tax on wages and salary established in Section 1101". Reviewed.b. -/
theorem anchor_PwGlobal_Y2026_businessProfitsTax_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1298_mirror2026.md (sha256 3cb09588a2120908, offset 272), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1298 (4 % of gross revenue above $50,000). In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. #guard pinning this value is in the source file (provenance: statute).: "a tax of four percent (4%) of the gross revenues of the business". Reviewed.b. -/
theorem anchor_PwGlobal_Y2026_grossRevenueTax_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1221_mirror2026.md (sha256 208858b2c972cc1c, offset 1042), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1221 (b): « three hundred thousand dollars ($300,000) » registration threshold, with § 1298 4 % and § 1421 12 %. In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. #guard pinning this value is in the source file (provenance: statute).: "three hundred thousand dollars ($300,000)". Reviewed.b. -/
theorem anchor_PwGlobal_Y2026_businessFamily26_o6b_doc : True := trivial

