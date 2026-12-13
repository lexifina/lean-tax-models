import SbTax.Basic

/-!
# SbTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sb_npf_cap109_s-013.md (sha256 d6bb66d3f4c1b374, offset 424), in force: Solomon Islands National Provident Fund Act (Cap. 109) s. 13(1)(a), AG reprint as in force 5 Feb 2024: no contribution if earned less than $20.00 in the preceding month: "no contribution shall be payable in any one month for an employee who in the preceding month: (i) earned less than $20.00; or (ii) worked for fewer than 6 days". Reviewed. -/
theorem anchor_SbTax_npfMinMonth_o4 : SbTax.npfMinMonth = 20 := by decide
