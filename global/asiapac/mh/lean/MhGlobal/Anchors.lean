import MhGlobal.G2Vat2

/-!
# MhGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mh_consumption_tax_act2025_pl2025-47_wb20251126.txt (sha256 efc988218e30b03c, offset 25518), in force: Consumption Tax Act 2025 (P.L. 2025-47, 48 MIRC Ch. 9), rate section (3) (b) 12 % and registration threshold $300,000, in force from 1.10.2026 (s. 959 (2)); enacted text (an archived copy of the official RMI Parliament PDF): "(3) The rate of consumption tax is: Page13 48MIRCCh.9§2 Consumption Tax Act 2025 1 (a) in the case of a taxable supply that is a zero-rated supply, 0%; 2 or 3 (b) in any other case, 12%. 4 §908. Person Liable to Account for Consumption Tax 5 (1) The liability for consumption tax on a taxable supply arises at the time 6 of the supply and shall be accounted for to the Secretary by the 7 registered p". Reviewed. -/
theorem anchor_MhGlobal_G2Vat2_vat26_1 : MhGlobal.G2Vat2.vat26_1.standard = 12 * 100 ∧ MhGlobal.G2Vat2.vat26_1.threshold = 300000 := by decide
