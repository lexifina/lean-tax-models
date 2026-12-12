import AlGlobal.Y2026.Model

/-!
# AlGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akciza_61-2012_v7.txt (sha256 2efc723fb001d81b, offset 150584), in force: Ligji 61/2012 për akcizat, qbz.gov.al consolidated version 7 (.txt derived + ARCHIVE_INDEX), Shtojca 1 T200 cigarettes: 7750 lekë per 1000 sticks from 1.1.2026: "duhan 7500 lekë/1000 fije më 1 janar 2025; 7750 lekë/1000 fije më 1 janar 2026.". Reviewed. -/
theorem anchor_AlGlobal_Y2026_Excise_ak26 : ((AlGlobal.Y2026.Excise.ak26.head?).map fun r => r.perUnitNum * 1000 / r.perUnitDen) = some 7750 := by decide
