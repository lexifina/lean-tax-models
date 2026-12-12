import KnGlobal.Consumption

/-!
# KnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_ch18_47_2017.txt (sha256 ef0d6a997911b551, offset 66700), in force: Value Added Tax Act Cap. 18.47 (Revised Edition 31.12.2017) s. 27 (1) (a) 17 percent and (d) 10 percent (hotel accommodation); the temporary 13 % of January-June 2025 (vatH1) has ended; no later amendment held: "Rate of tax. 27. (1) The rate of tax payable under the provisions of this Act shall be calculated in accordance with the provisions of this Act at the rate of— (a) 17 percent of the value of every taxable supply by a taxable person in Saint Christopher and Nevis; (b) 17 percent of the value of every imported goods or imported services, other than an exempt imported goods or imported services; (c) ". Reviewed. -/
theorem anchor_KnGlobal_Consumption_vat : KnGlobal.Consumption.vat.standard = 17 * 100 ∧ KnGlobal.Consumption.vat.reduced = 10 * 100 := by decide
