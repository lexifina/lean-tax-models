import UyGlobal.Social

/-!
# UyGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_tasas_fonasa_10314.txt (sha256 d8a9b2c4a01ef6f8, offset 5814), in force: Banco de Previsión Social, Tasas Fonasa (bps.gub.uy page 10314, Ley 18.211 arts. 61 and 66): personal 3 % up to 2,5 BPC (+2 % spouse), above 2,5 BPC 4,5 % without and 6 % with children (+2 % spouse: 6,5 / 8 %); employer 5 %: "los aportes patronales con una tasa del 5 %". Reviewed. -/
theorem anchor_UyGlobal_Social_fonasa : UyGlobal.Social.fonasa.sched = TaxKernel.Schedule.flat (5 * 100) := by decide
