import DzTax.Basic

/-!
# DzTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_jo_F2006060.txt (sha256 715c1c33035652f1, offset 54171), in force: Décret exécutif n° 06-339 du 25 septembre 2006 (JORADP 2006 n° 60) art. 1 table: worker share 1,50 + 6,75 + 0,50 + 0,25 = 9 % (no later amendment held): "Assurances sociales 12,50 % 1,50 % --- 14 % Accidents du travail et maladies 1,25 % --- --- 1,25 % professionnelles Retraite 10 % 6,75 % 0,50 % 17,25 % Assurance - chômage 1% 0,50 % --- 1,50 % Retraite anticipée 0,25 % 0,25 % --- 0,50 % Total 25 % 9%". Reviewed. -/
theorem anchor_DzTax_cnasWorkerBp : DzTax.cnasWorkerBp = 9 * 100 := by decide
