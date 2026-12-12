import ZwGlobal.Y2026.Consumption

/-!
# ZwGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zw_zimra_pn_4441.pdf.txt (sha256 ec4be0be6e980e2f, offset 171), in force: ZIMRA Public Notice 4441 (VAT rate change, effective 1.1.2026): standard 15.5 %: "the change of VAT rate from 15% to 15.5% effective 01 January 2026". Reviewed. -/
theorem anchor_ZwGlobal_Y2026_vatX26 : ZwGlobal.Y2026.vatX26.standard = 155 * 10 := by decide
