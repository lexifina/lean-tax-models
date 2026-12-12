import BwGlobal.Consumption
import BwGlobal.Y2026.Corporate
import BwGlobal.Y2026.Model

/-!
# BwGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bw_ita2026_burs_20261211.txt (sha256 cc8cd252c566a0b1, offset 234931), in force: Income Tax Act, 2026 (No. 13 of 2026, assent 29.06.26, commencement 01.07.2026; Supplement A to the Government Extraordinary Gazette of 1.7.2026, BURS download), Schedule 1 Part I para 1 non-resident individuals: 5 % to 84,000, 4,200 + 12.5 %, 8,700 + 18.75 %, 15,450 + 25 %, 76,450 + 27.5 % (points at each band top): "Non-resident Individuals Taxable Income Rate 0 – 84,000 5 per cent of every Pula 84,001 – 120,000 4, 200 + 12.5 per cent of excess over P84, 000 120,001 – 156,000 8, 700 + 18.75 per cent of excess over P120, 000 156,001 – 400,000 15, 450 + 25 per cent of excess over P156, 000 400,001 and above 76, 450 + 27.5 per cent of excess over P400, 000". Reviewed. -/
theorem anchor_BwGlobal_Y2026_schedNR : BwGlobal.Y2026.schedNR = TaxKernel.Schedule.ofList [(0, 5 * 100), (84000, 1250), (120000, 1875), (156000, 25 * 100), (400000, 2750)] ∧ BwGlobal.Y2026.schedNR.tax TaxKernel.Rule.unitDown 84000 = 4200 ∧ BwGlobal.Y2026.schedNR.tax TaxKernel.Rule.unitDown 120000 = 8700 ∧ BwGlobal.Y2026.schedNR.tax TaxKernel.Rule.unitDown 156000 = 15450 ∧ BwGlobal.Y2026.schedNR.tax TaxKernel.Rule.unitDown 400000 = 76450 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bw_ita2026_burs_20261211.txt (sha256 cc8cd252c566a0b1, offset 236680), in force: Income Tax Act, 2026 (No. 13 of 2026, assent 29.06.26, commencement 01.07.2026; Supplement A to the Government Extraordinary Gazette of 1.7.2026, BURS download), Schedule 1 Part I para 6 (a)-(d): dividends 10, interest 15, royalties 15, technical fees 15 per cent, from 1.7.2026: "6. The rates of non-resident withholding tax are — Type of Income Rate (a) Dividends 10 per cent (b) Interest 15 per cent (c) Royalties 15 per cent (d) Technical fees 15 per cent". Reviewed. -/
theorem anchor_BwGlobal_Y2026_whtR26 : BwGlobal.Y2026.whtR26.amount { kind := .dividend, amount := 1000000 } = 10 * 1000000 / 100 ∧ BwGlobal.Y2026.whtR26.amount { kind := .interest, amount := 1000000 } = 15 * 1000000 / 100 ∧ BwGlobal.Y2026.whtR26.amount { kind := .royalty, amount := 1000000 } = 15 * 1000000 / 100 ∧ BwGlobal.Y2026.whtR26.amount { kind := .services, amount := 1000000 } = 15 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bw_vat2026_burs_20261211.txt (sha256 7d94fa45ee6d64a2, offset 24791), in force: Value Added Tax Act, 2026 (BURS download, law/bw_vat2026_burs_20261211.pdf): rate section (2) (b) 14 per cent; commencement by the Minister's Order (date blank in this copy): "(2) The rate of VAT shall be, for — (a) a taxable supply that is a zero-rated supply, zero per cent; and (b) any other taxable supply, a taxable import, or a reverse charged supply, a rate of 14 per cent.". Reviewed. -/
theorem anchor_BwGlobal_vatX : BwGlobal.vatX.standard = 14 * 100 := by decide
