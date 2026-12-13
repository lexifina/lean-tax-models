import RwTax.Basic

/-!
# RwTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rw_cbhi_pmo_001_2026.txt (sha256 1a92a0b935b8bb24, offset 16513), in force: 2026: "of the employee’s net salary. The". Reviewed. -/
-- provenance: statute (P.M.O. n° 001/03 of 16/02/2026 art. 5(1), OG Special 23/02/2026: "The contribution of an employee in a State organ and private sector is 0,5% of the employee's net salary"; in force 2026)
theorem anchor_RwTax_cbhiMonth_o5 : RwTax.cbhiMonth 300000 = (300000 - RwTax.payeMonth 300000 - RwTax.pensionMonth 300000 - RwTax.maternityMonth 300000) * 50 / 10000 ∧ RwTax.cbhiMonth 1234567 = (1234567 - RwTax.payeMonth 1234567 - RwTax.pensionMonth 1234567 - RwTax.maternityMonth 1234567) * 50 / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rw_027-2022_art-056_gl_20261212.md (sha256 d9d35a4a1b8a820a, offset 368), in force: Law n° 027/2022 of 20/10/2022 establishing taxes on income, art. 56 Table 2 (in force from the second year after 28/10/2022, so in 2025 and 2026), lexifina/rwanda-law@96da4c9 (Official Gazette texts as published; the repository holds Law n° 051/2023 as the only amendment of Law n° 027/2022 and none after it): "Table 2: From the second year after the commencement of this law Monthly Taxable Income in Tax Rate Rwandan francs (FRW) From To 0 60,000 0% 60,001 100,000 10% 100,001 200,000 20% 200,001 More 30%". Reviewed. -/
theorem anchor_RwTax_sched : RwTax.sched = TaxKernel.Schedule.ofList [(0, 0), (60000, 10 * 100), (100000, 20 * 100), (200000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rw_po086-01-2024_art-001_gl_20261212.md (sha256 df92197f0b6ad769, offset 0), in force: Presidential Order n° 086/01 of 12/12/2024 art. 1 (a): 12 % from 1.1.2025 (14 % only from 1.1.2027), shared equally under Law n° 05/2015 art. 8 (not saved), lexifina/rwanda-law@96da4c9 (Official Gazette texts as published; the repository holds Law n° 051/2023 as the only amendment of Law n° 027/2022 and none after it): "Article One: Contribution rate The rate of contribution under the mandatory pension scheme is fixed at the following percentage of the remuneration subject to contribution: (a) from 1st January 2025: 12%; (b) from 1st January 2027: 14%;". Reviewed. -/
theorem anchor_RwTax_pensionEmployee : RwTax.pensionEmployee = 12 * 100 / 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rw_law048_2023.txt (sha256 0168a295aa69c765, offset 100683), in force: Law n° 048/2023 of 05/09/2023 determining the sources of revenue of decentralised entities (OG Special 14/09/2023; official RRA PDF), in force 2026. Art. 42: 0 % to FRW 180,000, 20 % 180,001-1,000,000, 30 % above; art. 43(1): taxable = gross less 50 %. Conditions: individual owner of Rwanda immovable property, no bank-interest claim: modelled via rentalScope/input flag.: "20 % for an annual rental income from". Reviewed.B. -/
-- provenance: statute (Law n° 048/2023 arts 42-43: gross 3,000,000 -> taxable 1,500,000; 20 % x 820,000 = 164,000; 30 % x 500,000 = 150,000; total 314,000)
theorem anchor_RwTax_rentalDue_o5b : RwTax.rentalDue 3000000 = 314000 ∧ RwTax.rentalDue 2000000 = 164000 ∧ RwTax.rentalDue 360000 = 0 := by decide
