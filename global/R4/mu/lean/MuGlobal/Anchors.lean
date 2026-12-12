import MuGlobal.Y2026.Pit.Basic

/-!
# MuGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ITAConsolidated_20261211.txt (sha256 47561d70b23f4f78, offset 527462), in force: Income Tax Act 1995, MRA consolidation up to Finance Act 2026, First Schedule Part I (income year 2026-27): "PART I Chargeable income Rate of income tax % First 500,000 rupees 0 Next 500,000 rupees 10 Next 11 million rupees 20 Remainder 35". Reviewed. -/
theorem anchor_MuTax26_sched : MuTax26.sched = TaxKernel.Schedule.ofList [(0, 0), (500000, 1000), (500000 + 500000, 2000), (500000 + 500000 + 11000000, 3500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ITAConsolidated_20261211.txt (sha256 47561d70b23f4f78, offset 66411), in force: Income Tax Act 1995 s. 16C (3), MRA consolidation up to FA 2026: the individual FSC applies to income year 2025-26 only, so nil for 2026-27: "(3) The Fair Share Contribution shall be payable with respect to income derived by the individual for the income year commencing on 1 July 2025.". Reviewed. -/
theorem anchor_MuTax26_fscRate_2026 : MuTax26.fscRate = 0 := by decide
