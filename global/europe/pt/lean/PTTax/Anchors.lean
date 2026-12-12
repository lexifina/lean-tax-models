import PTTax.Params

/-!
# PTTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs78a_portal_20261211.txt (sha256 fd0f693168eb12df, offset 802), in force: CIRS art. 78.º-A n.º 1 a), Portal das Finanças codigo actualizado fetched 2026-12-11: "a) Por cada dependente o montante fixo de € 600". Reviewed. -/
theorem anchor_PTTax_dedDependent : PTTax.dedDependent = 600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs78a_portal_20261211.txt (sha256 fd0f693168eb12df, offset 1597), in force: CIRS art. 78.º-A n.º 2 a), Portal das Finanças fetched 2026-12-11: "2 - Às deduções previstas no número anterior somam-se os seguintes montantes: a) € 126 por cada dependente referido na alínea a) e € 63 a cada sujeito passivo referido na alínea b) do número anterior quando o dependente não ultrapasse três anos de idade". Reviewed. -/
theorem anchor_PTTax_dedUnder3 : PTTax.dedUnder3 = 126 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs78a_portal_20261211.txt (sha256 fd0f693168eb12df, offset 2115), in force: CIRS art. 78.º-A n.º 3 (Lei 24-D/2022), Portal das Finanças fetched 2026-12-11: "3 - Quando exista mais de um dependente, à dedução prevista nas alíneas a) e b) do n.º 1 somam-se os montantes de € 300 e € 150, respetivamente, para o segundo dependente e seguintes que não ultrapassem seis anos de idade". Reviewed. -/
theorem anchor_PTTax_dedSecondUnder6 : PTTax.dedSecondUnder6 = 300 * 100 := by decide
