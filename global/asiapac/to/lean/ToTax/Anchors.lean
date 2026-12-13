import ToTax.Basic

/-!
# ToTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/to_revenue_paye_2026-09-22.txt (sha256 b790602d1527ed6a, offset 1670), in force: Ministry of Revenue and Customs PAYE page "New Tax Rate - 1stJuly 2021" (Income Tax Regulations reg 14(2) rates); fetched 2026-09-22; in force 2026: "$0 - $12,000 0% (Tax Free) $12,001 - $30,000 10% $30,001 - $50,000 15% $50,001 - $70,000 20% $70,001 and over". Reviewed.B. -/
theorem anchor_ToTax_wageSched_o7b : ToTax.wageSched = TaxKernel.Schedule.ofList [(0, 0), (12000, 1000), (30000, 1500), (50000, 2000), (70000, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_nrbf_sch2.md (sha256 09a741f17fefcec4, offset 301), in force: National Retirement Benefits Fund Act (Cap. 8.08) Second Schedule (s. 20), after the first five years: employers 7.5 per cent, employees 5 per cent; in force 2026: "After the first five years of this 7.5 per cent 5 per cent Act". Reviewed.B. -/
theorem anchor_ToTax_nrbfRate_o7b : ToTax.nrbfRate = 500 := by decide
