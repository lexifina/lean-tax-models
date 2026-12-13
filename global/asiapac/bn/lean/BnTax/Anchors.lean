import BnTax.Basic

/-!
# BnTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bn_nrs_act_cap273_2024.txt (sha256 c85b1165ce45f5e7, offset 18134), in force: National Retirement Scheme Act Cap. 273, Revised Edition 2024 (B.L.R.O. 2/2024), in force 2026 (latest revised edition held; no later amendment in brunei-law mirror); s. 10(2) employee 8.5 % = 850 bp: "(2) Every employee shall pay to the Scheme monthly, in respect of himself, contributions at the rate of 8.5 per cent of his wages.". Reviewed. -/
theorem anchor_BnTax_spk_o8 : BnTax.spk.sched = TaxKernel.Schedule.flat 850 := by decide
