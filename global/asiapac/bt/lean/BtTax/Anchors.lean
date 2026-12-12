import BtTax.Basic

/-!
# BtTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2025_drc_20261211.txt (sha256 ee346deeac7553fe, offset 630938), in force: Income Tax Act of Bhutan 2025 Schedule 1 para 1 (DRC PDF, fetched 2026-12-11): nil to 300 000, 5 / 10 / 15 / 20 / 25 / 30 % at 300 000 / 500 000 / 750 000 / 1 200 000 / 2 000 000 / 3 500 000 (fixed amounts 10 000 / 35 000 / 102 500 / 262 500 / 637 500 agree): "taxable income does Nil not exceed Nu. 300,000. Where the total taxable income 5% of the amount by which the exceeds Nu. 300,000 but does not total taxable income exceeds Nu. exceed Nu. 500,000. 300,000. Where the total taxable income Nu. 10,000 plus 10% of the amount exceeds Nu. 500,000 but does not by which the total taxable income exceed Nu. 750,000. exceeds Nu. 500,000. Where the total taxable". Reviewed. -/
theorem anchor_BtTax_sched2026 : BtTax.sched2026 = TaxKernel.Schedule.ofList [(0, 0), (300000, 500), (500000, 1000), (750000, 1500), (1200000, 2000), (2000000, 2500), (3500000, 3000)] := by decide
