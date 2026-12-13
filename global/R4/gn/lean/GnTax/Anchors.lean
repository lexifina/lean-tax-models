import GnTax.Basic

/-!
# GnTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gn_cnss_cotisations_employeurs.txt (sha256 a13043e655e1ecd3, offset 4011), in force: CNSS Guinee authority page 'Cotisations sociales employeurs' (dateModified 2023-08-18, held copy captured 2026-11-28, still the page served; no later CNSS rate text found), applied for 2026: "Employeur 18% Salarié 5%" -- text 5 x 100 = 500. Reviewed. -/
theorem anchor_GnTax_cnssEmpBp : GnTax.cnssEmpBp = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gn_cnss_cotisations_employeurs.txt (sha256 a13043e655e1ecd3, offset 3811), in force: CNSS Guinee authority page 'Cotisations sociales employeurs' (dateModified 2023-08-18, held copy captured 2026-11-28, still the page served; no later CNSS rate text found), applied for 2026; monthly ceiling: "Le plafond est de 2 500 000 GNF" -- text 2500000 x 1 = 2500000. Reviewed. -/
theorem anchor_GnTax_cnssPlafond : GnTax.cnssPlafond = 2500000 := by decide
