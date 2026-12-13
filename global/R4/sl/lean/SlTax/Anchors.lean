import SlTax.Basic

/-!
# SlTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_ita2000_to_fa2017_nra.txt (sha256 d5ccb3882a5111a3, offset 58408), in force: Income Tax Act 2000 (Act No. 8 of 2000) s. 38 (2), NRA compilation as amended to Finance Act 2017 (pdftotext -layout); 'thirty percent' = 30 %; Finance Acts 2021-2026 (FA 2021, 2022, 2023, 2024, 2026 in exchange/law/SL and law/) read for this provision: not amended, so in force throughout 2026: "(2) An individual's contributions to a complying retirement fund shall be allowable to the extent of thirty percent of his employment income in the year less any contributions for his benefit by an employer.". Reviewed.b. -/
theorem anchor_SlTax_retirementCapPct_o3b : SlTax.retirementCapPct = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_finance_act_2020_nra_ocr.txt (sha256 c6f3b62a4b9af5cc, offset 16649), in force: Finance Act 2020 s. 21 (a) replacing ITA 2000 First Schedule Part I, in operation 1 January 2020 (OCR of the NRA scan, page image checked: bands 7,200,000 Nil / 15 % to 14,400,000 / 20 % to 21,600,000 / 25 % to 28,800,000 / 30 % above; OCR line '2 1,600,000' read as 21,600,000); amounts in old leones, model in new leones (Currency Redenomination: 1 new leone = 1,000 old leones, hence /1000); Finance Acts 2021-2026 do not amend Part I, so in force throughout 2026: "If annual achargeable income is. The tax is Less or equal to 7,200,000.00 Nill >Le7,200,000 but up to -Le 14,400,000 15%". Reviewed.b. -/
theorem anchor_SlTax_sched_o3b : SlTax.sched = TaxKernel.Schedule.ofList [(0, 0), (7200000 / 1000, 0 * 100 + 15 * 100), (14400000 / 1000, 20 * 100), (21600000 / 1000, 25 * 100), (28800000 / 1000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_nassit_act2001_ocr.txt (sha256 72281c4fd8e46ef3, offset 22296), in force: National Social Security and Insurance Trust Act 2001 (Act No. 5 of 2001) s. 25 (1), OCR of the NASSIT scan; no later amendment of the 5 % worker rate found in the saved texts (amending acts not held: noted): "end of each month, a worker’ s contribution of an amount equal to 5% of the worker’ s earnings for that month". Reviewed.b. -/
theorem anchor_SlTax_nassitWorkerBp_o3b : SlTax.nassitWorkerBp = 5 * 100 := by decide
