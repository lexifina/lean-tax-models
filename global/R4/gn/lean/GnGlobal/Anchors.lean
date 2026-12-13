import GnGlobal.Social
import GnGlobal.Y2026.Model

/-!
# GnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gn_cnss_prestations_familiales_wb20250508.txt (sha256 f8fed4fa0b4c1b33, offset 3278), in force: CNSS Guinee authority page 'Prestations familiales' as archived 8.5.2025 (page lastmod 2023-08-17), applied for 2026: "les allocations familiales sont payées mensuellement à raison de 9000 FG par enfant" -- text 9000 x 1 = 9000. Reviewed. -/
theorem anchor_GnGlobal_Y2026_cnssAllocFamMonth : GnGlobal.Y2026.cnssAllocFamMonth = 9000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gn_cnss_decret_D94_089_partie_reglementaire.txt (sha256 15c8d1225d387c44, offset 107506), in force: Decret D/94/089 (partie reglementaire du Code de securite sociale) art. 167, CNSS upload 2023/08, no amendment found; base limit < 16 (apprentice < 18, student/infirm < 20 not modelled). CNSS summary page says 'moins de 17 ans'; the decree is followed: "âgé de moins de 16 ans ou de moins de 18 ans pour I'enfant placé en apprentissage" -- text 16 x 1 = 16. Reviewed. -/
theorem anchor_GnGlobal_Y2026_cnssAllocFamAgeLimit : GnGlobal.Y2026.cnssAllocFamAgeLimit = 16 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gn_cnss_cotisations_employeurs.txt (sha256 a13043e655e1ecd3, offset 3811), in force: CNSS Guinee authority page 'Cotisations sociales employeurs' (dateModified 2023-08-18, held copy captured 2026-11-28, still the page served; no later CNSS rate text found), applied for 2026; employer 18 % of pay up to 2 500 000 a month (12 x 2 500 000 = 30 000 000 a year); floor 550 000 not modelled: "Le plafond est de 2 500 000 GNF Le plancher est de 550 000 GNF Le taux des cotisations sociales Il représente 23% du salaire soumis à cotisation. Ce taux de financement est reparti ainsi qu’il suit : Employeur 18% Salarié 5%". Reviewed. -/
theorem anchor_GnGlobal_cnss_cap : (GnGlobal.cnss.run [] GnGlobal.cnssT []).map (·.due) = [12 * 2500000 * 18 / 100] := by decide
