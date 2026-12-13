import JeGlobal.Model

/-!
# JeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/je_itl1961_art092a_mirror.md (sha256 c0b81184821a4d10, offset 466), in force: Income Tax (Jersey) Law 1961 Art. 92A '"low income threshold" is £21,250'; jerseylaw.je consolidation in force from 2026-06-17 (mirror), applies to year of assessment 2026: "“low income threshold” is £21,250;". Reviewed.b. -/
theorem anchor_JeGlobal_threshold26_o3b : JeGlobal.threshold26 0 false = 21250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/je_itl1961_art095_mirror.md (sha256 5010769bfb2536fc, offset 383), in force: ITL 1961 Art. 95(1) child increase 'exemption threshold of £3,950' per child; consolidation in force 2026: "an increase in his or her exemption threshold of £3,950". Reviewed.b. -/
theorem anchor_JeGlobal_threshold26_art95_o3b : JeGlobal.threshold26 1 false - JeGlobal.threshold26 0 false = 3950 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/je_itl1961_art098a_mirror.md (sha256 300580a0d9c48d55, offset 1663), in force: ITL 1961 Art. 98A(1) 'exemption threshold of £5,900' (individual without spouse resident with child); consolidation in force 2026: "exemption threshold of £5,900". Reviewed.b. -/
theorem anchor_JeGlobal_threshold26_art98A_o3b : JeGlobal.threshold26 0 true - JeGlobal.threshold26 0 false = 5900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/je_itl1961_art092c_mirror.md (sha256 46b3c7918729d70c, offset 303), in force: ITL 1961 Art. 92C '26% of the amount by which the individual's total income exceeds that threshold' (marginal relief); 20 % standard rate not anchored (Finance Law, not saved); in force 2026: "an amount equal to 26% of the amount by which the individual’s total income exceeds that threshold". Reviewed.b. -/
theorem anchor_JeGlobal_unitTax26_o3b : JeGlobal.unitTax26 0 10000 = 2000 ∧ JeGlobal.unitTax26 9000 10000 = 260 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/je_ssl1974_sch1c_mirror.md (sha256 0c9629eca2922357, offset 1834), in force: Social Security (Jersey) Law 1974 Sch. 1C para. 3(6)(b) LTC percentage 'for 2020 and ensuing years, 1.5%'; para. 2 limit = annual equivalent of year's Class 1 UEL (LAW_FIX O3b); consolidation in force from 2026-01-01: "(b) for 2020 and ensuing years, 1.5%.". Reviewed.b. -/
theorem anchor_JeGlobal_ltc26_o3b : JeGlobal.ltc26 10000 100000 = 150 := by decide
