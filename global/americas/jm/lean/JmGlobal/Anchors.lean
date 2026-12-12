import JmGlobal.Y2026.Model

/-!
# JmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/propertytax_sched1_gl_2017.txt (sha256 52b6c27da7401c63, offset 96), in force: Property Tax Act, First Schedule as substituted by the Property Tax (Amendment) Act 6 of 2017 (lexifina/jamaica-law@1833a42 consolidation, items 1-5; no later amendment held): $1,000 to $400,000, then 0.50 / 0.55 / 0.60 / 0.65 % by slice to $4,500,000; points at each item edge (items 6-9 above $4.5 m are not in this file): "All parishes 1. On property the unimproved value of which is $400,000.00 or less $1,000.00 2. On property the unimproved value ... of which exceeds $400,000.00 but does not exceed$800,000.00 afor the first$400,000.00 ... $1,000.00 b for every dollar thereafter ... 0.50% 3. On property the unimproved value of which exceeds $800,000.00 but does not exceed$1,500,000.00 afor the first$400,000.00 $1,00". Reviewed. -/
theorem anchor_JmGlobal_Y2026_jmPropertyTax : JmGlobal.Y2026.jmPropertyTax 400000 = 1000 ∧ JmGlobal.Y2026.jmPropertyTax 800000 = 1000 + 50 * 400000 / 10000 ∧ JmGlobal.Y2026.jmPropertyTax 1500000 = 1000 + 50 * 400000 / 10000 + 55 * 700000 / 10000 ∧ JmGlobal.Y2026.jmPropertyTax 3000000 = 1000 + 50 * 400000 / 10000 + 55 * 700000 / 10000 + 60 * 1500000 / 10000 ∧ JmGlobal.Y2026.jmPropertyTax 4500000 = 1000 + 50 * 400000 / 10000 + 55 * 700000 / 10000 + 60 * 1500000 / 10000 + 65 * 1500000 / 10000 := by decide
