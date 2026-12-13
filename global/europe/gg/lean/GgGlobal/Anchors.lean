import GgGlobal.Model

/-!
# GgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gg_p-2025-127-the-social-insurance-rates-of-contributions-and-benefits-etc.md (sha256 7b3b4c560ef19b40, offset 884), in force: s. 2(a): "the upper weekly earnings limit for primary and secondary Class 1 contributions shall be £3,780.00"; annual = 3,780 x 52 = 196,560 (s. 2(b) monthly £16,380 x 12 = 196,560, same). Weekly/monthly period aggregation not modelled. Social Insurance (Rates of Contributions and Benefits, etc.) Ordinance, 2025 (Guernsey, island level; States of Deliberation P.2025/127 draft as approved), guernsey-law mirror copy law/gg_p-2025-127-the-social-insurance-rates-of-contributions-and-benefits-etc.md; s. 13(2): in force 1st January 2026: "(a) the upper weekly earnings limit for primary and secondary Class 1 contributions shall be £3,780.00, and". Reviewed. -/
theorem anchor_O2_GgGlobal_ggSsc26Uel_doc : True := trivial
-- provenance: statute (Ordinance 2025 s. 2(a) UEL GBP 3,780/week x 52 = 196,560; s. 2(b) 16,380 x 12 = 196,560)
#guard GgGlobal.ggSsc26Uel == 3780 * 52
#guard GgGlobal.ggSsc26Uel == 16380 * 12

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gg_p-2025-127-the-social-insurance-rates-of-contributions-and-benefits-etc.md (sha256 7b3b4c560ef19b40, offset 610), in force: s. 1(a): "the percentage rate of a primary Class 1 contribution shall be 7.5%". Check wages 123,457: 7.5 % = 9,259.275 -> 9,259; wages 250,000 capped at 196,560: 14,742. Conditions: rate, ceiling modelled; age/LEL tests as in the model (LEL not in this text). Social Insurance (Rates of Contributions and Benefits, etc.) Ordinance, 2025 (Guernsey, island level; States of Deliberation P.2025/127 draft as approved), guernsey-law mirror copy law/gg_p-2025-127-the-social-insurance-rates-of-contributions-and-benefits-etc.md; s. 13(2): in force 1st January 2026: "(a) the percentage rate of a primary Class 1 contribution shall be 7.5%, and". Reviewed. -/
theorem anchor_O2_GgGlobal_ggSscEmployee26Amt_doc : True := trivial
-- provenance: statute (Ordinance 2025 s. 1(a) 7.5 %; 123,457 x 7.5 % = 9,259.275 -> 9,259; min(250,000, 196,560) x 7.5 % = 14,742)
#guard GgGlobal.ggSscEmployee26Amt { age := 40, wages := 123457 } == 9259
#guard GgGlobal.ggSscEmployee26Amt { age := 40, wages := 250000 } == 14742

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gg_p-2025-127-the-social-insurance-rates-of-contributions-and-benefits-etc.md (sha256 7b3b4c560ef19b40, offset 687), in force: s. 1(b): "the percentage rate of a secondary Class 1 contribution shall be 7.1%". Check wages 123,457: 7.1 % = 8,765.447 -> 8,765; wages 250,000 capped at 196,560: 13,955.76 -> 13,956. Social Insurance (Rates of Contributions and Benefits, etc.) Ordinance, 2025 (Guernsey, island level; States of Deliberation P.2025/127 draft as approved), guernsey-law mirror copy law/gg_p-2025-127-the-social-insurance-rates-of-contributions-and-benefits-etc.md; s. 13(2): in force 1st January 2026: "(b) the percentage rate of a secondary Class 1 contribution shall be 7.1%.". Reviewed. -/
theorem anchor_O2_GgGlobal_ggSscEmployer26Amt_doc : True := trivial
-- provenance: statute (Ordinance 2025 s. 1(b) 7.1 %; 123,457 x 7.1 % = 8,765.447 -> 8,765; 196,560 x 7.1 % = 13,955.76 -> 13,956)
#guard GgGlobal.ggSscEmployer26Amt { age := 40, wages := 123457 } == 8765
#guard GgGlobal.ggSscEmployer26Amt { age := 40, wages := 250000 } == 13956

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gg_the-family-allowances-ordinance-2025.md (sha256 c25a37102f8b4957, offset 1345), in force: s. 1: allowance "in respect of each child in the family, is at the rate of £18.40 a week"; s. 3: "The gross household income limit ... is £125,000 per annum." Check 2 children, income 124,999: 2 x 52 x 18.40 = 1,913.60 -> 1,914; income 131,313: 0. Boundary at exactly 125,000 not pinned (section 1(1) of the 1950 Law not saved). Family Allowances Ordinance, 2025 (Guernsey, island level), guernsey-law mirror copy law/gg_the-family-allowances-ordinance-2025.md; Explanatory Memorandum: rate with effect from 5th January, 2026: "Allowances Law, in respect of each child in the family, is at the rate of £18.40 a week.". Reviewed. -/
theorem anchor_O2_GgGlobal_familyAllowance_doc : True := trivial
-- provenance: statute (Family Allowances Ordinance 2025 ss. 1, 3: GBP 18.40/week/child, limit GBP 125,000; 2 x 52 x 18.40 = 1,913.60 -> 1,914; income 131,313 -> 0)
#guard GgGlobal.familyAllowance 2026 { id := "t", year := 2026, children := [{ age := 5 }, { age := 10 }] } 124999 == 1914
#guard GgGlobal.familyAllowance 2026 { id := "t", year := 2026, children := [{ age := 5 }, { age := 10 }] } 131313 == 0
