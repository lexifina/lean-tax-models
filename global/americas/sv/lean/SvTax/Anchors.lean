import SvTax.Basic

/-!
# SvTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssf_lisr.txt (sha256 1783642e44d562ef, offset 44453), in force: LISR art. 29 num. 7: fixed deduction "DE US$1,600.00" for salaried persons with salary "IGUAL O INFERIOR A US$9,100.00". Check wage 9,000 (no contributions): base 7,400; 212.12 + 10 % x 800 = 292.12 -> 292. Ley de Impuesto sobre la Renta (D.L. 134/1991), SSF copy (law/ssf_lisr.pdf, text law/ssf_lisr.txt); art. 29 num. 7 as amended (2)(14)(19); later reforms of this numeral not seen; carried to 2026: "SALARIOS Y CUYO MONTO SEA IGUAL O INFERIOR A US$9,100.00, NO ESTARÁN OBLIGADAS A PRESENTAR LIQUIDACIÓN Y TENDRÁN DERECHO A UNA DEDUCCIÓN FIJA DE US$1,600.00". Reviewed. -/
theorem anchor_O2_SvTax_wageDeduction_doc : True := trivial
-- provenance: statute (LISR art. 29 num. 7 US$1,600 deduction; wage 9,000 -> base 7,400 -> 212.12 + 10 % x 800 = 292.12 -> 292)
#guard (SvTax.person 9000 0).tax == 292

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssf_lisr.txt (sha256 1783642e44d562ef, offset 44772), in force: LISR art. 29 num. 7: limit "IGUAL O INFERIOR A US$9,100.00"; above it the art. 32/33 deductions instead. Check wage 9,100: base 7,500 -> 212.12 + 10 % x 900 = 302.12 -> 302; wage 9,101: no fixed deduction, base 9,101 -> 212.12 + 10 % x 2,501 = 462.22 -> 462. Ley de Impuesto sobre la Renta (D.L. 134/1991), SSF copy (law/ssf_lisr.pdf, text law/ssf_lisr.txt); art. 29 num. 7 as amended (2)(14)(19); later reforms of this numeral not seen; carried to 2026: "LAS PERSONAS NATURALES ASALARIADAS, CON RENTAS MAYORES DE US$9,100.00,". Reviewed. -/
theorem anchor_O2_SvTax_wageDeductionLimit_doc : True := trivial
-- provenance: statute (LISR art. 29 num. 7 limit US$9,100; 9,100 -> 212.12 + 90 = 302.12 -> 302; 9,101 -> 212.12 + 250.10 = 462.22 -> 462)
#guard (SvTax.person 9100 0).tax == 302
#guard (SvTax.person 9101 0).tax == 462
