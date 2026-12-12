import CnmoGlobal.Property

/-!
# CnmoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mo_lei13_2025_orcamento2026_dsaj.html (sha256 8c3a7af3d255c2cb, offset 29118), in force: Lei n.º 13/2025 (Orçamento de 2026), DSAJ text: for 2026 a fixed deduction of MOP 3,500 from the contribuição predial urbana (individuals): "para o ano econmico de 2026, uma deduo colecta da contribuio predial urbana pelo valor fixo de $3 500,00 (trs mil e quinhentas patacas)". Reviewed. -/
theorem anchor_CnmoGlobal_Property_moReduction : CnmoGlobal.Property.moReduction { id := "h", household := { id := "h" } } = 3500 := by decide
