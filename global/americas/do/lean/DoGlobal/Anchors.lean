import DoGlobal.Y2026.Social

/-!
# DoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tss_reso01-2025_wb20250404.txt (sha256 5e3dc0586578b187, offset 9478), in force: TSS Resolución 01-2025 (11.3.2025), Tercero: monthly caps from 1.4.2025 and from 1.2.2026 (an archived copy of the TSS PDF); 2026 = January at the 2025 cap + 11 months at the 2026 cap, whole pesos down: SVDS 433 496 / 464 460: "TERCERO: SE FIJA el tope de salario cotizable del Régimen Contributivo del Sistema de Seguridad Social (SDSS), para el Seguro de Vejez, Discapacidad y Sobrevivencia, el Seguro Familiar de Salud, y el Seguro de Riesgos Laborales, como sigue: Con efectividad al Con efectividad al 01 Régimen Contributivo 01 de abril 2025 de febrero 2026 Seguro de Riesgos Laboral RD$86,699.20 RD$92,892.00 Seguro Famil". Reviewed. -/
theorem anchor_DoGlobal_Y2026_Social_topeSvds26 : DoGlobal.Y2026.Social.topeSvds26 = 433496 + 11 * 464460 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tss_reso01-2025_wb20250404.txt (sha256 5e3dc0586578b187, offset 9478), in force: TSS Resolución 01-2025 (11.3.2025), Tercero: monthly caps from 1.4.2025 and from 1.2.2026 (an archived copy of the TSS PDF); 2026 = January at the 2025 cap + 11 months at the 2026 cap, whole pesos down: SFS 216 748 / 232 230: "TERCERO: SE FIJA el tope de salario cotizable del Régimen Contributivo del Sistema de Seguridad Social (SDSS), para el Seguro de Vejez, Discapacidad y Sobrevivencia, el Seguro Familiar de Salud, y el Seguro de Riesgos Laborales, como sigue: Con efectividad al Con efectividad al 01 Régimen Contributivo 01 de abril 2025 de febrero 2026 Seguro de Riesgos Laboral RD$86,699.20 RD$92,892.00 Seguro Famil". Reviewed. -/
theorem anchor_DoGlobal_Y2026_Social_topeSfs26 : DoGlobal.Y2026.Social.topeSfs26 = 216748 + 11 * 232230 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tss_reso01-2025_wb20250404.txt (sha256 5e3dc0586578b187, offset 9478), in force: TSS Resolución 01-2025 (11.3.2025), Tercero: monthly caps from 1.4.2025 and from 1.2.2026 (an archived copy of the TSS PDF); 2026 = January at the 2025 cap + 11 months at the 2026 cap, whole pesos down: SRL 86 699,20 / 92 892: "TERCERO: SE FIJA el tope de salario cotizable del Régimen Contributivo del Sistema de Seguridad Social (SDSS), para el Seguro de Vejez, Discapacidad y Sobrevivencia, el Seguro Familiar de Salud, y el Seguro de Riesgos Laborales, como sigue: Con efectividad al Con efectividad al 01 Régimen Contributivo 01 de abril 2025 de febrero 2026 Seguro de Riesgos Laboral RD$86,699.20 RD$92,892.00". Reviewed. -/
theorem anchor_DoGlobal_Y2026_Social_topeSrl26 : DoGlobal.Y2026.Social.topeSrl26 = (8669920 + 11 * 9289200) / 100 := by decide
