import LsGlobal.Corporate
import LsGlobal.Y2026.Pit.Basic

/-!
# LsGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ln24_2026_ocr_o3b.txt (sha256 b8ad53afbe0b9dca, offset 1020), in force: Income Tax (Amendment) Regulations LN 24 of 2026 reg. 4: Second Schedule band M77,760 (OCR 'M77,760 00'), in force 1 April 2026 (reg. 1, OCR 'Ist April, 2026'): "deleting the. amount “M74.040.00”; and substituting the amount “M77,760 00".". Reviewed.b. -/
theorem anchor_LsTax26_band_o3b : LsTax26.band = 77760 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ln24_2026_ocr_o3b.txt (sha256 b8ad53afbe0b9dca, offset 865), in force: Income Tax (Amendment) Regulations LN 24 of 2026 reg. 3: s. 73 personal credit M12,240 (OCR 'M12;240.00'), in force 1 April 2026: "deleting the amount “M11,640.00"; and’substituting the amount “M12;240.00”.". Reviewed.b. -/
theorem anchor_LsTax26_credit_o3b : LsTax26.credit = 12240 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita1993_2012_pdftotext.txt (sha256 4e01fe22ba02cda4, offset 23166), in force: ITA 1993 s. 27(1): first M500 of savings interest exempt (conditions: one savings account, resident, not a minor: s. 27(2) account conditions not modelled) (ITA 1993 consolidated to 1.4.2012; no later amendment of this provision found in ls/law, exchange/law/LS or the lesotho-law mirror: LN 2022/035, 2023/032, 2024/025, 2025/050 and LN 24/2026 amend only s. 73 and the Second Schedule amounts): "The first M500 of interest derived from one savings account by a resident individual who is not a minor is exempt from income tax.". Reviewed.b. -/
theorem anchor_LsTax26_interestExempt_o3b : LsTax26.interestExempt = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita1993_2012_pdftotext.txt (sha256 4e01fe22ba02cda4, offset 162767), in force: ITA 1993 Third Schedule item 4 resident companies 'Other income 25%' (manufacturing 10 % item 3 not modelled) (ITA 1993 consolidated to 1.4.2012; no later amendment of this provision found in ls/law, exchange/law/LS or the lesotho-law mirror: LN 2022/035, 2023/032, 2024/025, 2025/050 and LN 24/2026 amend only s. 73 and the Second Schedule amounts): "Other income 25%". Reviewed.b. -/
theorem anchor_LsGlobal_citR_o3b : LsGlobal.citR.sched = TaxKernel.Schedule.flat 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita1993_2012_pdftotext.txt (sha256 4e01fe22ba02cda4, offset 83503), in force: ITA 1993 s. 107(1) dividend, interest, royalty to non-residents at the 'standard rate of tax' = s. 3 '"standard rate of tax" means a rate of 25%;' and s. 108(1) services 10 %; s. 107(2),(3) concessions not modelled (ITA 1993 consolidated to 1.4.2012; no later amendment of this provision found in ls/law, exchange/law/LS or the lesotho-law mirror: LN 2022/035, 2023/032, 2024/025, 2025/050 and LN 24/2026 amend only s. 73 and the Second Schedule amounts): "Withholding tax at the rate of 10% is payable on the gross amount of a payment under a Lesotho-source services contract". Reviewed.b. -/
theorem anchor_LsGlobal_whtR_o3b : LsGlobal.whtR.rules.map (·.rateBp) = [2500, 2500, 2500, 1000] := by decide
