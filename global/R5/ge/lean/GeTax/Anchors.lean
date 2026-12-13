import GeTax.Basic

/-!
# GeTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 216735), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 81(2): "2. As a result of renting out the residential space to an organisation, legal or a natural person for residential purposes, the income received by a natural person who makes no deductions from this income shall be taxed at the rate of 5%.". Reviewed. -/
theorem anchor_GeTax_rentRate : GeTax.rentRate = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 348040), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 130(1): "Article 130 – Taxation of dividends at the source 1. Dividends paid by a resident enterprise to a natural person, a non-entrepreneurial (non-commercial) legal entity or a non-resident enterprise shall be taxed at source at the rate of 5% of the amount payable.". Reviewed. -/
theorem anchor_GeTax_divRate : GeTax.divRate = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 351383), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 131(1): "Article 131 – Taxation of interest at the source 1. Interests paid by a non-resident's permanent establishment or by a resident, or on their behalf to a natural person or to a non-resident having no permanent establishment in Georgia shall be taxed at the source at the rate of 5% of the amount payable.". Reviewed. -/
theorem anchor_GeTax_intRate : GeTax.intRate = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 222151), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 82(1)(b4.a): "b 4 .a) pension contributions of up to GEL 6 000 in total made by a participant and/or in his/her favour during the year;". Reviewed. -/
theorem anchor_GeTax_privPenCap : GeTax.privPenCap = 6000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 233912), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 82(2)(a)(a.c): "a) taxable income up to GEL 3 000 earned by the following natural persons during a calendar year: a.a) citizens of Georgia who are veterans of World War II, veterans of military operations for the territorial integrity, freedom and independence of Georgia, and veterans of military operations in the territory of other states; a.b) a person awarded with an honorary title of ‘Kartvlis Deda’ (Mother o". Reviewed. -/
theorem anchor_GeTax_singleParentEx : GeTax.singleParentEx = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ge_gitlaw_3303_art3_20261212.txt (sha256 b10a046dcab75d72, offset 2182), in force: in force 2026: consolidated text in the georgia-law mirror (commit 4a85271f, history to Law 1874 of 30.09.2026), held in law/. Law 3303 art. 3(6)(ბ): employee contribution 2 % of taxable wage ("დასაბეგრი ხელფასის 2 პროცენტის ოდენობით"). 200 bp: "დასაქმებულის სახელითა და ხარჯით". Reviewed. -/
theorem anchor_O2_GeTax_penEmployee_doc : True := trivial
theorem anchor_O2_GeTax_penEmployee : GeTax.penEmployee = 200 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ge_gitlaw_3303_art3_20261212.txt (sha256 b10a046dcab75d72, offset 2592), in force: in force 2026: consolidated text in the georgia-law mirror (commit 4a85271f, history to Law 1874 of 30.09.2026), held in law/. Law 3303 art. 3(6)(გ): self-employed 4 % of income. 400 bp: "თვითდასაქმებულის შემოსავლის 4 პროცენტის ოდენობით". Reviewed. -/
theorem anchor_O2_GeTax_penSelf_doc : True := trivial
theorem anchor_O2_GeTax_penSelf : GeTax.penSelf = 400 := rfl
