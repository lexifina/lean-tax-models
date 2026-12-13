import DmTax.Basic

/-!
# DmTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_amd_act6_2018.txt (sha256 491419890cbafd80, offset 6595), in force: Income Tax (Amendment) Act 6 of 2018 s.11 (s.47 personal allowance thirty thousand dollars), s.1(4): deemed in force 1.1.2018; in force 2026. Conditions: modelled = resident individual allowance.: "Section 47 of the Act is amended by deleting the word section 47. “twenty-five” and substituting the word “thirty”". Reviewed. -/
-- provenance: statute (ITA (Amd) Act 6/2018 s. 11: s. 47 allowance thirty thousand)
theorem anchor_DmTax_allowance_o6 : DmTax.allowance = 30 * 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dss_ee_er_rate_table_2012-2031_2024-12.txt (sha256 1d9b2d7cd2451093, offset 1116), in force: DSS table of employee/employer rates 2012-2031: employee 6.75 % from January 2026; insurable ceiling $7,000/month per SRO 22/2019 (law/ss_coll_amend_sro22_2019.txt: deleting the figure “$6000” and substituting the figure “$7000;”). Conditions: modelled = employee rate to ceiling, age 16-64; not modelled = minimum wage floor rules.: "From January 2026 6.75% 8.00% 14.75%". Reviewed. -/
-- provenance: statute (DSS rate table Jan 2026 employee 6.75 %; SRO 22/2019 ceiling $7000; 6.75 % x 7000 = 472.5 -> 472, x 5000 = 337.5 -> 337)
theorem anchor_DmTax_ssMonth_o6 : DmTax.ssMonth 100000 = 675 * 7000 / 10000 ∧ DmTax.ssMonth 5000 = 675 * 5000 / 10000 := by decide
