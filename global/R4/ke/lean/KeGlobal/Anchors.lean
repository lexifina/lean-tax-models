import KeGlobal.Capital
import KeGlobal.Consumption
import KeGlobal.Corporate
import KeGlobal.Y2026.Social

/-!
# KeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 345138), in force: Income Tax Act (Cap. 470), KRA official consolidation incl. Act No. 19 of 2026, Third Schedule Head B para 2 (a) (ix): 6.00 shillings in each twenty shillings (30 %) for the year of income 2021 and each subsequent year: "2. The corporate rate of tax shall be– (a) in the case of a resident company– Rate in each twenty shillings (i) deleted by Act No. 19 of 2026, s. 21(a) (ii) for the year of income 1990 8.50 (iii) for the year of income 1991 8.00 (iv) for the year of income 1992 7.50 (v) for the year of income 1993 upto and including 7.00 the year of income 1997 (vi) for the year of income 1998 up to and including ". Reviewed. -/
theorem anchor_KeGlobal_ct : KeGlobal.ct.sched = TaxKernel.Schedule.flat (6 * 10000 / 20) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_value_added_tax_act_2026_kra_official.pdf.txt (sha256 742f93e5915805e8, offset 30802), in force: Value Added Tax Act (Cap. 476), KRA official consolidation 2026, s. 5 (2) (b): sixteen per cent: "(2) The rate of tax shall be— (a) in the case of a zero-rated supply, zero per cent; or (aa) deleted by Act No. 4 of 2023, s. 30(a); (ab) deleted by Act No. 4 of 2023, s. 30(b); (b) in any other case, sixteen per cent". Reviewed. -/
theorem anchor_KeGlobal_vatK : KeGlobal.vatK.standard = 16 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_nssf_year4_notice_gaa_20261211.txt (sha256 7d9356ca7e881416, offset 878), in force: NSSF Notice to Employers, Year 4 (2026) contribution rates (Government Advertising Agency, gaa.go.ke): from February 2026 LEL 9,000, UEL 108,000, 6 % each side (maximum 540 + 5,940); NSSF Act Cap. 258 Third Schedule (law/ke_nssf_act_2013_nssf_official.pdf): Year 3 UEL = 2 x NAE and Year 4 = 3 x NAE, so January 2026 (Year 3, ended 31.1.2026 per the notice) is capped at 2 x 108,000 / 3 = 72,000; points 50,000 and 200,000 a month: "Year 4 Contribution Rates 2026 In Accordance of the Third Schedule of the NSSF Act (Cap 258) Category Amount in Kshs. Lower Earning Limit (Tier 1) 9,000.00 Contribution on Lower Limit (6% of lower limit) Maximum Contribution by Employee 540.00 Maximum Contribution by Employer 540.00 Maximum Tier 1 (per employee) NSSF Contributions from February, 2026 1,080.00 Upper Earning Limit (Tier 2) 108,000.0". Reviewed. -/
theorem anchor_KeGlobal_Y2026_nssfAmount26 : KeGlobal.Y2026.nssfAmount26 (12 * 50000) = 12 * (6 * 50000 / 100) ∧ KeGlobal.Y2026.nssfAmount26 (12 * 200000) = 6 * (2 * (108000 / 3)) / 100 + 11 * (540 + 5940) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 358042), in force: Income Tax Act (Cap. 470), KRA official consolidation incl. Act No. 19 of 2026, Third Schedule Head B para 5 (e): qualifying dividend 5 %, final; point 1 000 000: "(e) in respect of a qualifying dividend, ﬁve per cent of the amount payable which is a ﬁnal tax;". Reviewed. -/
theorem anchor_KeGlobal_divWht : (KeGlobal.divWht.run [] { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due) = [5 * 1000000 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 361539), in force: Income Tax Act (Cap. 470), KRA official consolidation incl. Act No. 19 of 2026, Third Schedule Head B para 10: residential rental income 7.5 % of gross receipts; point 1 000 000: "10. The rate of tax in respect of residential rental income shall be seven point ﬁve percent of the gross rental receipts". Reviewed. -/
theorem anchor_KeGlobal_rentTax : (KeGlobal.rentTax.run [] { id := "h", household := { id := "h" }, incomes := [{ kind := .rent, amount := 1000000 }] } []).map (·.due) = [75 * 1000000 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 362161), in force: Income Tax Act (Cap. 470), KRA official consolidation incl. Act No. 19 of 2026, Third Schedule Head B para 14: capital gains 15 %, final; point gain 2 000 000: "14. The rate of tax in respect of capital gains charged under section 3(2)(f) shall be ﬁfteen per cent which shall be a ﬁnal tax". Reviewed. -/
theorem anchor_KeGlobal_cgt : (KeGlobal.cgt.run [] { id := "h", household := { id := "h" }, disposals := [{ kind := .realEstate, proceeds := 5000000, cost := 3000000 }] } []).map (·.due) = [15 * (5000000 - 3000000) / 100] := by decide
