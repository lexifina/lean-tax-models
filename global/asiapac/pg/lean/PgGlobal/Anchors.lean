import PgGlobal.AnnualIncome
import PgGlobal.Y2026.Corporate
import PgGlobal.Y2026.Model
import PgGlobal.Y3Income4

/-!
# PgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pg_ita2025_pdis_20261211_ocr.txt (sha256 b1dc5925acdeed2b, offset 311768), in force: Income Tax Act 2025 (No. 11 of 2025), certified print (pdis.parliament.gov.pg, scanned; text by OCR, law/pg_ita2025_pdis_20261211_ocr.txt), effective 1 January 2026: Schedule 1 Part II (8)-(10) PGK 450 / 300 / 1,050 with s. 56 (2) (a)-(b) 15 % / 10 % and (4) (a) 35 % (same OCR text, s. 56); points: tax 10 000 with 1 and 3 dependants, tax 2 000 with 1 and 5 (cap 1 050 binds), tax 0: "(8) The amount specified for the purposes of Section 56(2)(a)(ii) is PGK 450.00. ° (9) The amount specified for the purposes of Section 56(2)(b)(ii) is PGK300.00. . (10) The amount specified for the purposes of Section 56(4)(a)(ii) is PGK1,050.00.". Reviewed. -/
theorem anchor_PgGlobal_Y2026_dependantCreditFor : PgGlobal.Y2026.dependantCreditFor 10000 1 = 450 ∧ PgGlobal.Y2026.dependantCreditFor 10000 3 = 450 + 2 * 300 ∧ PgGlobal.Y2026.dependantCreditFor 2000 1 = 15 * 2000 / 100 ∧ PgGlobal.Y2026.dependantCreditFor 2000 5 = 1050 ∧ PgGlobal.Y2026.dependantCreditFor 0 2 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pg_ita2025_pdis_20261211_ocr.txt (sha256 b1dc5925acdeed2b, offset 305410), in force: Income Tax Act 2025 (No. 11 of 2025), certified print (pdis.parliament.gov.pg, scanned; text by OCR, law/pg_ita2025_pdis_20261211_ocr.txt), effective 1 January 2026: Schedule 1 Part I (5) (d) any other company 30 % (the rate follows the dotted leader in the OCR text: 'aaaeesees30%'): "(5) The rate of income tax applicable to a company - » (a) for an approved superannuation fund.......0..0.ccccccccccsssseceeeeeeeeesesesndS% (6) for anon-approved superannuation fund. ............cccccecesssceeeeeeeeeseess3O% (c) for a financial institution licensed to operate as a commercial bank under the Banks and Financial Institutions Act 2000 are - (i) 35% of the taxable income under K300 In". Reviewed. -/
theorem anchor_PgGlobal_Y2026_Corporate_cit26 : PgGlobal.Y2026.Corporate.cit26.sched = TaxKernel.Schedule.flat (30 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pg_ita2025_pdis_20261211_sch1_p109-111_ocr400.txt (sha256 c70ba9694d6cc725, offset 3834), in force: Sch. 1 Part I (9): "(c) for a royalty - (i) paid to an associate ... 30%; (ii) any other royalty ... 10%; (d) for interest, a technical fee, annuity, or natural resource amount ... 15%; ... (f) for any other dividend or the repatriated profits of a PNG permanent establishment of a non-resident person ... 15%." Conditions: dividend (f) modelled; interest/technical fee (d) modelled; royalty (c)(ii) modelled, (c)(i) associate 30 % not modelled (no associate input). Income Tax Act 2025 (No. 11 of 2025), certified print (pdis.parliament.gov.pg, law/pg_ita2025_pdis_20261211.pdf sha256 632745a3), Schedule 1 Part I, pages 109-111 re-OCR at 400 dpi (law/pg_ita2025_pdis_20261211_sch1_p109-111_ocr400.txt); s. 1(2): applies to tax years commencing on or after 1 January 2026; in force for 2026: "(d) for interest, a technical fee, annuity, or natural resource". Reviewed. -/
theorem anchor_O2_PgGlobal_Y2026_Corporate_wht26_doc : True := trivial
-- provenance: statute (ITA 2025 Sch. 1 Part I (9)(f) dividend 15 %, (d) interest 15 %, (c)(ii) royalty 10 %, (d) technical fee 15 %; basis points 1500/1500/1000/1500)
#guard PgGlobal.Y2026.Corporate.wht26.rules.map (·.rateBp) == [1500, 1500, 1000, 1500]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pg_ita2025_pdis_20261211_sch1_p109-111_ocr400.txt (sha256 c70ba9694d6cc725, offset 715), in force: Sch. 1 Part I (2): non-resident individual, "The part of taxable income that does not exceed K20,000 ... 22%" (resident (1): 0 %); higher bands the same as residents. Check 37,777 -> min(37,777, 20,000) x 22 % = 4,400; 12,345 x 22 % = 2,715.9 -> 2,715 (whole kina down); 0 -> 0. Income Tax Act 2025 (No. 11 of 2025), certified print (pdis.parliament.gov.pg, law/pg_ita2025_pdis_20261211.pdf sha256 632745a3), Schedule 1 Part I, pages 109-111 re-OCR at 400 dpi (law/pg_ita2025_pdis_20261211_sch1_p109-111_ocr400.txt); s. 1(2): applies to tax years commencing on or after 1 January 2026; in force for 2026: "(2) The rates of income tax applicable to a non-resident individual for a tax year are - The part of taxable income that does not 22%". Reviewed. -/
theorem anchor_O2_PgGlobal_AnnualIncome_nrBand_doc : True := trivial
-- provenance: statute (ITA 2025 Sch. 1 Part I (2) 22 % up to K20,000; 37,777 -> 20,000 x 22 % = 4,400; 12,345 x 22 % = 2,715.9 -> 2,715)
#guard PgGlobal.AnnualIncome.nrBand 37777 == 4400
#guard PgGlobal.AnnualIncome.nrBand 12345 == 2715
#guard PgGlobal.AnnualIncome.nrBand 0 == 0

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pg_ita2025_pdis_20261211_sch1_p112_ocr400.txt (sha256 bc3ce4de33931723, offset 851), in force: Sch. 1 Part I (15): "The rate of withholding tax under Section 151(1) on dividends paid to a resident individual, resident partnership, or resident trust is 15%."; (17): "The rate of withholding tax under Section 151(4) on interest is 15%." 15 % = 3/20. Income Tax Act 2025 (No. 11 of 2025), certified print (pdis.parliament.gov.pg, law/pg_ita2025_pdis_20261211.pdf sha256 632745a3), Schedule 1 Part I, page 112 re-OCR at 400 dpi (law/pg_ita2025_pdis_20261211_sch1_p112_ocr400.txt); s. 1(2): applies to tax years commencing on or after 1 January 2026; in force for 2026: "(15) The rate of withholding tax under Section 151(1) on dividends paid to a resident individual,". Reviewed. -/
theorem anchor_O2_PgGlobal_Y3Income4_levies26_doc : True := trivial
-- provenance: statute (ITA 2025 Sch. 1 Part I (15) dividends 15 %, (17) interest 15 % = 3/20)
#guard PgGlobal.Y3Income4.levies26.map (fun l => (l.rateNum, l.rateDen)) == [(3, 20), (3, 20)]

/-! Exact-value pins for survivor literal sites (O2B, 13 Dec 2026). -/
namespace PgGlobal.PinsO2B
open TaxKernel

def hl (s : String) : TaxKernel.HouseholdLine :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.parseCanon j with | .ok h => h | .error _ => default
  | .error _ => default

-- provenance: statute (ITA 2025 s. 56(2)(a)-(b), (4)(a) "35 percent" / Sch. 1 Part II (10) PGK1,050, law/pg_ita2025_pdis_20261211_ocr.txt sha256 b1dc5925acdeed2b): tax 4,000, 5 dependants: first min(15 % x 4,000 = 600, 450) = 450; rest 4 x min(400, 300) = 1,200; sum 1,650; cap max(35 % x 4,000 = 1,400, 1,050) = 1,400 -> 1,400
#guard PgGlobal.Y2026.dependantCreditFor 4000 5 == 1400
-- provenance: statute (same: tax 3,100, 5 deps: 450 + 4 x 300 = 1,650; cap max(1,085, 1,050) = 1,085 -> 1,085)
#guard PgGlobal.Y2026.dependantCreditFor 3100 5 == 1085

-- provenance: statute (ITA 2025 s. 56(1) "dependant" (a)(i) spouse, (b)(i) taxable income not exceeding the Sch. 1 Part II (11) amount "PGK 1,040.00"; spouse income 1,040 -> 1 dependant, credit min(15 % x 5,000 = 750, 450) = 450; 1,041 -> no dependant, 0)
#guard PgGlobal.Y2026.dependantCredits26 (hl "{\"id\":\"s1\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":40,\"wages\":30000},{\"age\":40}]}") [5000, 0] [30000, 1040] == [450, 0]
#guard PgGlobal.Y2026.dependantCredits26 (hl "{\"id\":\"s1\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":40,\"wages\":30000},{\"age\":40}]}") [5000, 0] [30000, 1041] == [0, 0]

-- provenance: statute (ITA 2025 s. 56(1): "(ii) an unmarried child less than 16 years of age"; "student" means an individual "not less than 16 years of age but is less than 25 years of age" in full-time education; Sch. 1 Part II (11) PGK 1,040.00)
#guard PgGlobal.Y2026.qualifyingChildCount26 (hl "{\"id\":\"c1\",\"year\":2026,\"adults\":[{\"age\":40}],\"children\":[{\"age\":15},{\"age\":16}]}") == 1
#guard PgGlobal.Y2026.qualifyingChildCount26 (hl "{\"id\":\"c1\",\"year\":2026,\"adults\":[{\"age\":40}],\"children\":[{\"age\":15,\"married\":true}]}") == 0
#guard PgGlobal.Y2026.qualifyingChildCount26 (hl "{\"id\":\"c1\",\"year\":2026,\"adults\":[{\"age\":50}],\"children\":[{\"age\":16,\"student\":true},{\"age\":24,\"student\":true},{\"age\":25,\"student\":true}]}") == 2
#guard PgGlobal.Y2026.qualifyingChildCount26 (hl "{\"id\":\"c1\",\"year\":2026,\"adults\":[{\"age\":40}],\"children\":[{\"age\":10,\"income\":1040},{\"age\":10,\"income\":1041}]}") == 1
-- provenance: statute (s. 56(1) "invalid relative" "not less than 16 years of age": age 16 with the incapacity flag counts; age 15 counts as a child)
#guard PgGlobal.Y2026.qualifyingChildCount26 (hl "{\"id\":\"c1\",\"year\":2026,\"adults\":[{\"age\":40}],\"children\":[{\"age\":16,\"disabled\":true},{\"age\":30,\"disabled\":true}]}") == 2

-- provenance: statute (ITA 2025 Sch. 1 Part I (1), law/pg_ita2025_pdis_20261211_sch1_p109-111_ocr400.txt sha256 c70ba9694d6cc725: 0 % to K20,000, 30 % to K33,000, 35 % to K70,000, 40 % to K250,000, 42 % above; 263,457: 13,000 x 30 % = 3,900 + 37,000 x 35 % = 12,950 + 180,000 x 40 % = 72,000 + 13,457 x 42 % = 5,651.94 -> 94,501.94 -> 94,501 whole kina down)
#guard PgTax.table1.tax Rule.unitDown 263457 == 94501
-- provenance: statute (same table: 250,000 -> 3,900 + 12,950 + 72,000 = 88,850)
#guard PgTax.table1.tax Rule.unitDown 250000 == 88850

-- provenance: statute (Goods and Services Tax Act 2003 s. 8: "at the rate of 10% on the supply", law/pg_gst2003.pdf sha256 b9dd8b7d8ab6c86e; 10 % = 1000 bp; tax in a GST-inclusive 37,411 = 37,411 x 10/110 = 3,401)
#guard PgGlobal.Consumption.vat.standard == 1000
#guard PgGlobal.Consumption.vat.embedded { good := .clothing, amount := 37411 } == 3401

-- provenance: official-example (Internal Revenue Commission, irc.gov.pg Tax information, Stamp duty, as indexed: "over K140,000, is 5%", 4 % from K70,000 to K140,000, 3 % from K35,000 to K70,000; the page refused direct reading 2 Dec 2026, the Act's schedule not held: weak source)
#guard [PgGlobal.Y2026.pgStampRate 140001, PgGlobal.Y2026.pgStampRate 140000, PgGlobal.Y2026.pgStampRate 70001, PgGlobal.Y2026.pgStampRate 70000, PgGlobal.Y2026.pgStampRate 35000, PgGlobal.Y2026.pgStampRate 34999] == [5, 4, 4, 3, 3, 0]

end PgGlobal.PinsO2B
