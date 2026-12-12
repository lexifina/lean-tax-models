import TnTax.Basic

/-!
# TnTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/Loi2024_48.txt (sha256 c9474f725d70cf8f, offset 39470), in force: Loi n° 2024-48 du 9.12.2024 (LF 2025) art. 36, replacing the barème of Code IRPP/IS art. 44 I for income from 1.1.2025: 0 / 15 / 25 / 30 / 33 / 36 / 38 / 40 % at 5.000 / 10.000 / 20.000 / 30.000 / 40.000 / 50.000 / 70.000 dinars; the last amendment held (LF 2026 text not reachable: finances.gov.tn 404, iort.gov.tn no answer), so a 2026 change is not excluded by this anchor: "Art. 36 : 1) Est modifié le barème de l’impôt sur le revenu prévu au paragraphe I de l'article 44 du code de l'impôt sur le revenu des personnes physiques et de l'impôt sur les sociétés comme suit : Barème de l’impôt sur le revenu Taux effectif à la limite Tranches Taux supérieure 0 à 5.000 Dinars 0% 0% 5.000,001 à 10.000 Dinars 15% 7,50% 10.000,001 à 20.000 Dinars 25% 16,25% 20.000,001 à 30.000 D". Reviewed. -/
theorem anchor_TnTax_sched : TnTax.sched = TaxKernel.Schedule.ofList [(0, 0), (5000, 15 * 100), (10000, 25 * 100), (20000, 30 * 100), (30000, 33 * 100), (40000, 36 * 100), (50000, 38 * 100), (70000, 40 * 100)] := by decide
