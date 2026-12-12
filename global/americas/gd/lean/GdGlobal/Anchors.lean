import GdGlobal.Consumption

/-!
# GdGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_cap333a.txt (sha256 1cb9df59b3f02826, offset 38557), in force: Value Added Tax Act, Cap. 333A (Act 23 of 2009 as amended), s. 4 (3) (e) standard rate fifteen per cent, laws.gov.gd official PDF fetched 21.11.2026: "special rate is specified in another Act or in the Regulations, that rate; (e) in any other case, fifteen per cent.". Reviewed. -/
theorem anchor_GdGlobal_Consumption_vat : GdGlobal.Consumption.vat.standard = 15 * 100 := by decide
