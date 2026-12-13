import SzGlobal.Consumption
import SzGlobal.Corporate
import SzGlobal.Social
import SzGlobal.Y2026.Pit.Basic
import SzGlobal.Y2026.Social

/-!
# SzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sz_IncomeTaxAmendmentAct2023.ocr.txt (sha256 982cc13dcad3accb, offset 70155), in force: Income Tax (Amendment) Act 20 of 2023 s. 39 (new Third Schedule), in force from the year of assessment beginning 1 July 2024 (ERS RatesandThres; commencement notice under s. 1 (2) not held); unchanged for 2026; Part II: 0-100 000 20 %, 100 000-150 000 20 000 + 25 %, 150 000-200 000 32 500 + 30 %, above 200 000 47 500 + 33 %: "0 100.000 0+20% of the excess over 0 100 000 150 000 20 000 + 25% of taxable income in excess of 100.000 150 000 200 000 32 500 + 30% of taxable income in excess of 150 000 200 000 250.000 47 500+ 33% of taxable income in excess of 200 000 S31 PART Il Rates of". Reviewed.B. -/
theorem anchor_SzTax26_sched_o7b : SzTax26.sched = TaxKernel.Schedule.ofList [(0, 2000), (100000, 2500), (150000, 3000), (200000, 3300)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sz_IncomeTaxAmendmentAct2023.ocr.txt (sha256 982cc13dcad3accb, offset 67960), in force: Income Tax (Amendment) Act 20 of 2023 s. 39 (new Third Schedule), in force from the year of assessment beginning 1 July 2024 (ERS RatesandThres; commencement notice under s. 1 (2) not held); unchanged for 2026; Part I 1 (b) (i) E8 200, (ii) E2 700 if over the age of sixty: "cight thousand two hundred Emalangeni {E8,200) in any year of assessment; and, 330 (ii) of an additional amount not exceeding two thousand seven hundred Emalangeni if the person is over the age of sixty (60) years on the last day of the year of assessment; (c)". Reviewed.B. -/
theorem anchor_SzTax26_rebate_o7b : SzTax26.rebate 60 = 8200 ∧ SzTax26.rebate 61 = 10900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sz_IncomeTaxAmendmentAct2023.ocr.txt (sha256 982cc13dcad3accb, offset 67662), in force: Income Tax (Amendment) Act 20 of 2023 s. 39 (new Third Schedule), in force from the year of assessment beginning 1 July 2024 (ERS RatesandThres; commencement notice under s. 1 (2) not held); unchanged for 2026; Part I 1 (a) company 25 %: "for cach Lilangeni of taxable income, twenty-five per cent; (b) in the case of a person (other than a company or trust), as prescribed in Part IT of the Schedule and such rates of tax shall, in the case of a natural person, be reduced by way of a rebate — fi) ". Reviewed.B. -/
theorem anchor_SzGlobal_citR_o7b : SzGlobal.citR.sched = TaxKernel.Schedule.flat 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sz_IncomeTaxOrder1975.txt (sha256 43a322856042b298, offset 129215), in force: ITO 1975 s. 32B (1) (b) royalty and management charge 15 %; services 15 % (ERS RatesandThres "payments to non-resident contractor C 15%"); s. 27 interest "fifteen" per Act 20 of 2023 s. 11 (law/sz_IncomeTaxAmendmentAct2023.ocr.txt offset 24337); s. 21 (2) dividend "fifteen per centum" (proviso deleted by Act 2023 s. 10); in force 2026: "the rate of tax shall be fifteen percent of the gross amount of any royalty and fifteen percent of the gross amount of any management charge. Provided that the tax on royalties shall not be payable in respect of royalties accruing to any ecclesiastical, charit". Reviewed.B. -/
theorem anchor_SzGlobal_whtR_o7b : SzGlobal.whtR.rules.map (·.rateBp) = [1500, 1500, 1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sz_VATRateAmendmentRegulation2018.txt (sha256 e10423d481245728, offset 931), in force: VAT (Rates) (Amendment) Regulations 2018 (LN 112 of 2018), in force 1 August 2018, unchanged in 2026: 15 % standard: "The rate of Value Added Tax shall be fifteen percent (15%)”. MARTIN G, DLAMINI MINISTER FOR FINANCE The Government Printer, Mbabane ". Reviewed.B. -/
theorem anchor_SzGlobal_vatX_o7b : SzGlobal.vatX.standard = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sz_enpf_notice_LN5_2025.txt (sha256 966ac9b89b429bb7, offset 1619), in force: LN 5 of 2025 reg. 2 (1) (b)-(c), in force 1 Jan 2025 for five years; rate 5 % employee (Fund notice: maximum E460 = 230:230 on E4 600); tax year 2026/27 = 6 months 2026 at E4 300 + 6 months 2027 at E4 600: cap 53 400, 5 % = 2 670: "(b) Four Thousand Three Hundred Emalangeni (E4,300.00) or less during any calendar month for 2026; (c) Four Thousand Six Hundred Emalangeni (E4,600.00) or less during any calendar month for 2027; (d) Four Thousand Nine Hundred Emalangeni (E4,900.00) or less during any calendar month for 2028; and (e". Reviewed.B. -/
theorem anchor_SzTax26_enpf_o7b : SzTax26.enpf.amount 120000 = 5 * (6 * 4300 + 6 * 4600) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sz_enpf_notice_LN5_2025.txt (sha256 966ac9b89b429bb7, offset 1619), in force: LN 5 of 2025 reg. 2 (1) (b)-(c) month by month (12 x 4 300 = 51 600 for 2026 months, 12 x 4 600 = 55 200 for 2027 months, half a year each), 5 % employee: "(b) Four Thousand Three Hundred Emalangeni (E4,300.00) or less during any calendar month for 2026; (c) Four Thousand Six Hundred Emalangeni (E4,600.00) or less during any calendar month for 2027; (d) Four Thousand Nine Hundred Emalangeni (E4,900.00) or less during any calendar month for 2028; and (e". Reviewed.B. -/
theorem anchor_SzTax26_enpfMonthly_o7b : SzTax26.enpfMonthly 120000 = 5 * (6 * 4300 + 6 * 4600) / 100 ∧ SzTax26.enpfMonthly 30000 = 30000 * 5 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sz_enpf_notice_LN5_2025.txt (sha256 966ac9b89b429bb7, offset 1619), in force: LN 5 of 2025 reg. 2 (1) (b): calendar 2026 E4 300 a month, employer 5 % (Fund notice 230:230 rate): 12 x 4 300 x 5 % = 2 580: "(b) Four Thousand Three Hundred Emalangeni (E4,300.00) or less during any calendar month for 2026; (c) Four Thousand Six Hundred Emalangeni (E4,600.00) or less during any calendar month for 2027; (d) Four Thousand Nine Hundred Emalangeni (E4,900.00) or less during any calendar month for 2028; and (e". Reviewed.B. -/
theorem anchor_SzGlobal_Y2026_Social_enpf26_o7b : ((SzGlobal.Y2026.Social.enpf26.run [] (SzGlobal.Y2026.Social.co 96000 1) []).map (·.due)) = [12 * 4300 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sz_enpf_notice_LN5_2025.txt (sha256 966ac9b89b429bb7, offset 1619), in force: 2025 key (tax year 2025/26) applies the 2026 cap of LN 5 of 2025 reg. 2 (1) (b) (E4 300 a month, declared FT-grid year deviation pa/YEARCHECK_FT.md); 5 % employer: 12 x 4 300 x 5 % = 2 580: "(b) Four Thousand Three Hundred Emalangeni (E4,300.00) or less during any calendar month for 2026; (c) Four Thousand Six Hundred Emalangeni (E4,600.00) or less during any calendar month for 2027; (d) Four Thousand Nine Hundred Emalangeni (E4,900.00) or less during any calendar month for 2028; and (e". Reviewed.B. -/
theorem anchor_SzGlobal_enpf_o7b : ((SzGlobal.enpf.run [] SzGlobal.enpfT []).map (·.due)) = [12 * 4300 * 5 / 100] := by decide
