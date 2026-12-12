import NzTax.Params

/-!
# NzTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nz_ita2007_sch_wb20260719.txt (sha256 d8d88dccfe9e39c8, offset 451328), in force: Income Tax Act 2007 (NZ) schedule 1 part A clause 2, legislation.govt.nz version as at 10 July 2026: "2 Taxable income: companies To the extent to which a company does not have a basic rate under clauses 3 to 9 , the basic rate of income tax for the company on each dollar of the company’s taxable income is 0.28 .". Reviewed. -/
theorem anchor_NzTax_companyRate : NzTax.companyRate = 28 * 100 := by decide
