import LkGlobal.Y2026.Req18VatFinServ
import LkGlobal.Y2026.Req53TrustCgt

/-!
# LkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_vat_cons2025.txt (sha256 41ed7e8827f6ec6c, offset 145192), in force: VAT Act No. 14 of 2002, IRD consolidated text up to 2025 (26.12.2025): s. 25A (2) (d) (from 2.5.2016): financial services registration above Rs 3 million a quarter or Rs 12 million in twelve months: "(d) where the value of such supplies for a period of three [s 10 (2) of 20 of months exceeds three million rupees or for a period of 2016 ] twelve months exceeds twelve million rupees". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req18VatFinServ_regThresholdAnnual : LkGlobal.Y2026.Req18VatFinServ.regThresholdAnnual = 12000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_vat_cons2025.txt (sha256 41ed7e8827f6ec6c, offset 162888), in force: VAT Act No. 14 of 2002, IRD consolidated text up to 2025 (26.12.2025): s. 25C (6): no tax where the value addition of a calendar month does not exceed Rs 75,000: "(6) Notwithstanding the provisions of subsection (2) of Section 25A, no [s 9 of 13 of 2004] tax shall be charged from any person liable to such tax, if the value w.e.f. 1/7/2003 addition calculated in accordance with the provisions of this section does not in respect of any calendar month exceed seventy five thousand rupees.". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req18VatFinServ_deMinimisMonthly : LkGlobal.Y2026.Req18VatFinServ.deMinimisMonthly = 75000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_vat_cons2025.txt (sha256 41ed7e8827f6ec6c, offset 157155), in force: VAT Act No. 14 of 2002, IRD consolidated text up to 2025 (26.12.2025): s. 25C (3) (g): 18 % from 1.1.2022; anchors 2026 dates before 1.7.2026 only (the 20.5 % of VAT (Amendment) Act No. 14 of 2026 is not saved): "(g) commencing on or after January 1, 2022, shall be eighteen per centum.". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req18VatFinServ_rateBpAt : LkGlobal.Y2026.Req18VatFinServ.rateBpAt "2026-01-01" = 18 * 100 ∧ LkGlobal.Y2026.Req18VatFinServ.rateBpAt "2026-06-30" = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 385675), in force: Inland Revenue Act No. 24 of 2017, IRD consolidation (an archived copy 8.3.2026): Third Schedule (f): single gain up to Rs 50,000: "(f) a gain made by a resident individual from the realisation of an investment asset that does not exceed Rs. 50,000 and where the total gains made by the resident individual from the realisation of investment assets in the year of assessment do not exceed Rs. 600,000". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req53TrustCgt_deMinimisSingleGain : LkGlobal.Y2026.Req53TrustCgt.deMinimisSingleGain = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 385675), in force: Inland Revenue Act No. 24 of 2017, IRD consolidation (an archived copy 8.3.2026): Third Schedule (f): total gains of the year up to Rs 600,000: "(f) a gain made by a resident individual from the realisation of an investment asset that does not exceed Rs. 50,000 and where the total gains made by the resident individual from the realisation of investment assets in the year of assessment do not exceed Rs. 600,000". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req53TrustCgt_deMinimisAnnualTotal : LkGlobal.Y2026.Req53TrustCgt.deMinimisAnnualTotal = 600000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 356251), in force: Inland Revenue Act No. 24 of 2017, IRD consolidation (an archived copy 8.3.2026): First Schedule para 3 (2) (a): trust investment-asset gains 10 %; anchors the para 3 (2) schedule before the model commencement date 3.6.2026 only (the later 30 / 15 % rest on an amending Act not saved): "(2) Where a trust’s taxable income includes gains from the realisation of investment assets, then – (a) those gains, shall be taxed to the trust at the rate of 10%;". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req53TrustCgt_rateBp : LkGlobal.Y2026.Req53TrustCgt.rateBp .para3_2 "2026-01-01" = 10 * 100 := by decide
