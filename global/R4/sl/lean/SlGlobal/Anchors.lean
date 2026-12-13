import SlGlobal.Capital
import SlGlobal.Consumption
import SlGlobal.Y2026.Consumption
import SlGlobal.Y2026.Corporate
import SlGlobal.Y2026.Model

/-!
# SlGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_finance_act_2026_act1_nra_20261127.txt (sha256 b66f310b17cb39d2, offset 17849), in force: The Finance Act, 2026 (Act No. 1 of 2026, Sierra Leone Gazette Extraordinary Vol. CLXVII No. 3 of 7.1.2026, s. 1: in operation from 1 January 2026; NRA PDF, fetched 27.11.2026; copied by A25 from exchange/law/SL + ARCHIVE_INDEX, text by pdftotext -raw), s. 13 (a): ITA 2000 First Schedule Part III resident company rate 25 % -> 30 %: "13. The First Schedule to the Income Tax Act 2000 is amended in (a) Part III by repealing the 25% relating to the rate of tax applicable to resident companies in Sierra Leone for a year of assessment and replacing it with 30%". Reviewed. -/
theorem anchor_SlGlobal_Y2026_citR26_a25 : SlGlobal.Y2026.citR26.sched = TaxKernel.Schedule.flat (30 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_finance_act_2026_act1_nra_20261127.txt (sha256 b66f310b17cb39d2, offset 20388), in force: The Finance Act, 2026 (Act No. 1 of 2026, Sierra Leone Gazette Extraordinary Vol. CLXVII No. 3 of 7.1.2026, s. 1: in operation from 1 January 2026; NRA PDF, fetched 27.11.2026; copied by A25 from exchange/law/SL + ARCHIVE_INDEX, text by pdftotext -raw), s. 14 (b)-(d): ITA 2000 Second Schedule Part II dividends, interest and management/professional fees 15 -> 20 %; rents and royalties (s. 120) 15 % as set by the Finance Act 2024 s. 12 (sl/law/sl_finance_act_2024_nra_20261127), not amended in 2026: "14. The Second Schedule to the Income Tax Act 2000 is amended Amendment of Second in Part II as followsSchedule (a) to Act No 8 repealing the 10% rate corresponding to of 2000. 'payments to contractors (section 117)' item under the 'type of payment' column of that part and replacing it with 20%; (b) repealing the 15% rate corresponding to the 'Dividends (section 118)' item under the 'type of payme". Reviewed. -/
theorem anchor_SlGlobal_Y2026_whtR26_a25 : SlGlobal.Y2026.whtR26.rules.map (·.rateBp) = [20 * 100, 20 * 100, 20 * 100, 15 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_finance_act_2026_act1_nra_20261127.txt (sha256 b66f310b17cb39d2, offset 4465), in force: The Finance Act, 2026 (Act No. 1 of 2026, Sierra Leone Gazette Extraordinary Vol. CLXVII No. 3 of 7.1.2026, s. 1: in operation from 1 January 2026; NRA PDF, fetched 27.11.2026; copied by A25 from exchange/law/SL + ARCHIVE_INDEX, text by pdftotext -raw), s. 3: Excise Act 1982 First Schedule: 24.02 cigarettes NLe3 per packet of 20 sticks; 27.10 B petrol NLe5.0 and C diesel NLe5.0 per litre (wine row untouched, not compared here): "24.02 Cigarette containing tobacco NLe3 per packet of 20 sticks". Reviewed. -/
theorem anchor_SlGlobal_Y2026_accises26_a25 : ((SlGlobal.Y2026.accises26.filter (fun e => e.good != .wine)).map (fun e => (e.perUnitNum, e.perUnitDen))) = ([(5 * 1000, 1000), (5 * 1000, 1000), (3 * 1000 / 20, 1000)] : List (Int × Int)) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_finance_act_2023_act14_nra_20261202.txt (sha256 dd57b3ab9cf6dfe1, offset 12128), in force: The Finance Act, 2023 (Act No. 14 of 2023; NRA PDF, copied by A25 from exchange/law/SL + ARCHIVE_INDEX) s. 6: ITA 2000 s. 7A and First Schedule Part III rate of minimum alternate tax for resident companies 3 % of turnover from 1.1.2023; the Finance Act 2026 s. 5 replaces s. 7A (1) (MAT always compared) and does not change the rate: "Rate of minimum alternate tax - 3%". Reviewed. -/
theorem anchor_SlGlobal_Y2026_minT26_a25 : SlGlobal.Y2026.minT26.bp = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_ita2000_to_fa2017_nra.txt (sha256 d5ccb3882a5111a3, offset 212891), in force: Income Tax Act 2000 s. 7 and Second Schedule Part I, NRA compilation as amended to Finance Act 2017; Finance Act 2024 s. 12 (a) only inserts the MAT line and Finance Act 2026 s. 14 changes Part II items only, so Part I 25 % is in force throughout 2026: "Rates of tax on chargeable income of non-resident other than income to which Part II applies: 25%". Reviewed.b. -/
theorem anchor_SlGlobal_Y2026_nrRate_o3b : SlGlobal.Y2026.nrRate = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_gst_act2009_mirror.md (sha256 879df02735955a40, offset 29250), in force: Goods and Services Tax Act 2009 s. 14 (3) (b) (lexifina sierra-leone-law mirror of the official text); vatX26 reuses vatX; Finance Act 2026 s. 25 amends only the Second Schedule exemptions, rate in force throughout 2026: "in any other case, 15 per cent.". Reviewed.b. -/
theorem anchor_SlGlobal_vatX_o3b : SlGlobal.vatX.standard = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_finance_act_2024_nra_20261127.txt (sha256 8607eb2426464ebe, offset 13603), in force: Finance Act 2024 s. 12 (b) new First Schedule Part IV (residents): dividends (s. 118) 15 %, interest (s. 119) 15 % (2nd and 3rd entries of the rate column); Finance Act 2026 s. 13 (b) changes only the rent rate, so both in force throughout 2026: "Type of payment Payments to contractors (section 117) Dividends (section 118) Interests (section 119) Management/professional fees Rents Royalties (section 120) Annuities (section 121(2) (a)) Natural resource payments (122) Real property (section 123) Winnings of Le 1,000 and above from any lottery Rate 5% 15% 15%". Reviewed.b. -/
theorem anchor_SlGlobal_divWht_o3b : SlGlobal.divWhtBp = 15 * 100 ∧ SlGlobal.intWhtBp = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl_finance_act_2024_nra_20261127.txt (sha256 8607eb2426464ebe, offset 13603), in force: Finance Act 2024 s. 12 (b) new First Schedule Part IV: interest (s. 119) 15 %; Finance Act 2026 s. 13 (b) changes only the rent rate: "Type of payment Payments to contractors (section 117) Dividends (section 118) Interests (section 119) Management/professional fees Rents Royalties (section 120) Annuities (section 121(2) (a)) Natural resource payments (122) Real property (section 123) Winnings of Le 1,000 and above from any lottery Rate 5% 15% 15%". Reviewed.b. -/
theorem anchor_SlGlobal_intWht_o3b : SlGlobal.intWhtBp = 15 * 100 := by decide
