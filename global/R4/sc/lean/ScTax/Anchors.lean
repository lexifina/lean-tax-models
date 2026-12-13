import ScTax.Basic

/-!
# ScTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sc_si38_2022_s-002_gl_0e7b753a.md (sha256 1ec29b8a26c760e3, offset 848), in force: Seychelles Pension Fund (Membership and Contribution) Regulations 2005 reg 3(2)(b) as substituted by S.I. 38/2022 reg 2 (lexifina/seychelles-law @cd2363cf); S.I. 115/2023 amends reg 3(3),(4) self-employed only; in force 2026; 5 % = 500 bp: "(b)st 5% of the worker's total gross salary from 1 January 2023.". Reviewed. -/
theorem anchor_ScTax_spfEmployee_o8 : ScTax.spfEmployeeBp = 500 := by decide
