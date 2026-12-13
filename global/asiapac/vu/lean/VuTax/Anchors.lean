import VuTax.Basic

/-!
# VuTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vu_vnpf_act_cap189_consol2026.txt (sha256 59dcd124d611598e, offset 31551), in force: VNPF Act Cap 189 Consolidated Edition 2026 s.25(1A), in force 2026: employee 6 %; 60000 -> 3600: "employer is to pay 6 percent and the employee is to pay 6 percent.". Reviewed.C. -/
theorem anchor_VuTax_vnpf : VuTax.vnpf.amount 60000 = 3600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vu_vnpf_act_cap189_consol2026.txt (sha256 59dcd124d611598e, offset 31707), in force: VNPF Act Cap 189 Consolidated Edition 2026 s.25(2), in force 2026: no contribution below VT 3 000 a month; annual model floor 12 x 3000 = 36000: "total amount of the remuneration paid to that employee by any one employer is less than VT 3,000.". Reviewed.C. -/
theorem anchor_VuTax_vnpfFloor : VuTax.vnpfFloor = 36000 := by decide
