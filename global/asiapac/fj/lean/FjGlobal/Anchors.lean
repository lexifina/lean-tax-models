import FjGlobal.Consumption
import FjGlobal.Corporate
import FjGlobal.ExciseDetails
import FjGlobal.Y2026.Model
import FjGlobal.Y2026.Pit.Basic

/-!
# FjGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/act21_2026.txt (sha256 146ed9b9acb517a7, offset 515), in force: FNPF Act 2011 s 37(4A) inserted by Act 21 of 2026 s 2; 1 Aug 2026 - 31 Jul 2027: "(4A) Notwithstanding subsection (4), the amount of contributions for an employee for a month from 1 August 2026 to 31 July 2027, is the amount equal to 16% of the total wages". Reviewed.B. -/
theorem anchor_FjTax26_fnpfTotal26 : FjTax26.fnpfTotal26 = 16 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fnpf_s39.json (sha256 668265fc6477547e, offset 1152), in force: FNPF Act 2011 s 39(1) unchanged by Act 21 of 2026; from 1 Aug 2026: "eight-eighteenths or 44.4%". Reviewed.B. -/
theorem anchor_FjTax26_fnpfEmployeeDen26 : FjTax26.fnpfEmployeeDen26 = 18 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_s67_mirror.md (sha256 86cdbe8ff0178855, offset 89), in force: Income Tax Act 2015 s 67(1)(a), consolidation revised to 1 Aug 2025; 2026. Literal lifted into FjTax26.cgtExemptLimit (outputs unchanged): "a capital gain made by a resident individual or Fijian citizen that does not exceed $30,000". Reviewed.B. -/
theorem anchor_FjTax26_persons : FjTax26.cgtExemptLimit = 30000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/local_government_s58.txt (sha256 b5b32d2d189195cb, offset 147), in force: Local Government Act 1972 s 58 (general rate max 10 cents) plus s 59 (law/local_government_s59.txt: special rates 'shall not in the aggregate exceed 5 cents in the dollar'); municipal councils, Fiji; 2026: "rate not exceeding in any one year 10 cents in the dollar". Reviewed.B. -/
theorem anchor_FjGlobal_Y2026_municipalRates : FjGlobal.Y2026.municipalRates.maxNum = 10 + 5 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_S15_20261126.txt (sha256 7a24c2262ed0c8df, offset 154), in force: VAT Act 1991 s 15(1) before Act 10 of 2025: to 31 July 2025 (2025 key only): "at the rate of 15% on the supply". Reviewed.B. -/
theorem anchor_FjGlobal_Consumption_vat1 : FjGlobal.Consumption.vat1.standard = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/act10_2025_vat_budget.txt (sha256 44e82a2fd50bf72f, offset 3073), in force: VAT Act 1991 s 15(1) as amended by Act 10 of 2025 s 5, from 1 Aug 2025; in force 2026: "Section 15(1) of the Principal Act is amended by deleting “15%” and substituting “12.5%”". Reviewed.B. -/
theorem anchor_FjGlobal_Consumption_vat2 : FjGlobal.Consumption.vat2.standard = 125 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/excise_SCH2.PT1_20261126.txt (sha256 2093b371334948af, offset 1968), in force: Excise Act 1986 Schedule 2 Part 1 items 3.01-5.02, consolidation 21 Oct 2026; 2026: "3.01 Ale, beer, stout, porter and other fermented liquors and cider and perry of an alcoholic strength of 3.00% by volume or less $1.90 per litre 3.02 Ale, beer, stout, porter and other fermented liquors and cider and perry of an alcoholic strength of 3.01% by volume or more $2.21 per litre 4.00 Spirits— 4.01 ethyl alcohol or neutral spirits, undenatured, of a strength not less than 80° Gay Lussac". Reviewed.B. -/
theorem anchor_FjGlobal_Consumption_exciseOn : (FjGlobal.Consumption.exciseOn {good := .beer, amount := 0, quantity := 100000, abvBp := 500}).map (·.1) = some 221 ∧ (FjGlobal.Consumption.exciseOn {good := .beer, amount := 0, quantity := 100000, abvBp := 300}).map (·.1) = some 190 ∧ (FjGlobal.Consumption.exciseOn {good := .spirits, amount := 0, quantity := 100000, abvBp := 1000}).map (·.1) = some 135 ∧ (FjGlobal.Consumption.exciseOn {good := .spirits, amount := 0, quantity := 100000, abvBp := 4000}).map (·.1) = some 4161 ∧ (FjGlobal.Consumption.exciseOn {good := .spirits, amount := 0, quantity := 100000, abvBp := 6000}).map (·.1) = some 4371 ∧ (FjGlobal.Consumption.exciseOn {good := .wine, amount := 0, quantity := 100000, abvBp := 1200}).map (·.1) = some 293 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rates_schedule_20261126.txt (sha256 d36a011fa6b68928, offset 1970), in force: Rates Regulations 2016 Schedule para (3)(c), consolidation read 26 Nov 2026; 2026 (listed branch: para (3)(b) 15% for 7 years, applied in the 2025/2026 run by the company charge): "(c) in respect of any other company ................ ................ ................ ................ ................ ....... 25% for tax year 2023 onwards". Reviewed.B. -/
theorem anchor_FjGlobal_Corporate_rateOf : FjGlobal.Corporate.rateOf {} = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rates_schedule_20261126.txt (sha256 d36a011fa6b68928, offset 2306), in force: Rates Regulations 2016 Schedule para (5)(a),(b); dividends exempt (Exempt Income Regs Part 5(1)); 2026: "(5) The rates of non-resident withholding tax are— (a) in respect of a royalty, management fee, natural resource amount, or fee for the provision of professional or other independent services ................ ................ ................ ................ ................ ....... 15% (b) in respect of an interest ................ ................ ................ ................ .............". Reviewed.B. -/
theorem anchor_FjGlobal_Corporate_wht : FjGlobal.Corporate.wht.rules.map (·.rateBp) = [0, 10*100, 15*100, 15*100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/excise_SCH2.PT1_20261126.txt (sha256 2093b371334948af, offset 2399), in force: Excise Act 1986 Schedule 2 Part 1 items 4.02, 4.05, 5.01, 5.02, 3.01/3.02, consolidation 21 Oct 2026; 2026: "4.02 denatured spirits of any strength— $0.22 per litre 4.03 spirits (other than spirits specified in item nos 4.01 and 4.02) of a strength exceeding 11.49° Gay Lussac but not exceeding 57.12° Gay Lussac— $41.61 per litre 4.04 spirits (other than spirits specified in item nos 4.01 and 4.02) of a strength exceeding 57.12° Gay Lussac— $72.86 per litre of alcohol 4.05 Ready to drink mixtures of any a". Reviewed.B. -/
theorem anchor_FjGlobal_ExciseDetails_detail : (FjGlobal.ExciseDetails.detail (default : TaxKernel.Global.CanonGlobal) {good := .wine, amount := 1, quantity := 100000, abvBp := 1200} { sub := "sparkling" }).price.map (·.1) = some 335 ∧ (FjGlobal.ExciseDetails.detail (default : TaxKernel.Global.CanonGlobal) {good := .wine, amount := 1, quantity := 100000, abvBp := 1200} { sub := "still" }).price.map (·.1) = some 293 ∧ (FjGlobal.ExciseDetails.detail (default : TaxKernel.Global.CanonGlobal) {good := .spirits, amount := 1, quantity := 100000, abvBp := 4000} { sub := "denatured" }).price.map (·.1) = some 22 ∧ (FjGlobal.ExciseDetails.detail (default : TaxKernel.Global.CanonGlobal) {good := .beer, amount := 1, quantity := 100000, abvBp := 500} {}).price.map (·.1) = some 221 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fnpf_s39.json (sha256 668265fc6477547e, offset 1152), in force: FNPF Act 2011 s 39(1), official text updated 10 Aug 2026; 2026: "eight-eighteenths or 44.4%". Reviewed.B. -/
theorem anchor_FjTax26_fnpfEmployeeDen : FjTax26.fnpfEmployeeDen = 18 ∧ FjTax26.fnpfEmployeeNum = 8 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fnpf_s37_mirror.md (sha256 719f0cf2e2ee864e, offset 947), in force: FNPF Act 2011 s 37(4); applies to months January-July 2026 (s 37(4A) from 1 Aug 2026): "contributions for an employee for a month is the amount equal to 18% of the total wages". Reviewed.B. -/
theorem anchor_FjTax26_fnpfTotal : FjTax26.fnpfTotal = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/exempt_schedule_20261126.txt (sha256 1867f61863eeb2d6, offset 12202), in force: Income Tax (Exempt Income) Regulations 2016 Schedule Part 4 para (9), consolidation read 26 Nov 2026; 2026: "(9) Interest derived from a Bank— (a) by a senior citizen (55 years old or above) or a pensioner in a year, which— (i) does not exceed $30,000". Reviewed.B. -/
theorem anchor_FjTax26_interestExemptLimit : FjTax26.interestExemptLimit = 30000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rates_schedule_20261126.txt (sha256 d36a011fa6b68928, offset 588), in force: Income Tax (Rates of Tax and Levies) Regulations 2016 Schedule para (1) resident individuals, laws.gov.fj consolidation read 26 Nov 2026; in force for tax year 2026: "0–30,000 Nil 30,001–50,000 18% of excess over $30,000 50,001–270,000 $3,600 + 20% of excess over $50,000 270,001–300,000 $47,600 + 33% of excess over $270,000 300,001–350,000 $57,500 + 34% of excess over $300,000 350,001–400,000 $74,500 + 35% of excess over $350,000 400,001–450,000 $92,000 + 36% of excess over $400,000 450,001–500,000 $110,000 + 37% of excess over $450,000 500,001–1,000,000 $128,5". Reviewed.B. -/
theorem anchor_FjTax26_sched : FjTax26.sched = TaxKernel.Schedule.ofList [(0,0),(30000,18*100),(50000,20*100),(270000,33*100),(300000,34*100),(350000,35*100),(400000,36*100),(450000,37*100),(500000,38*100),(1000000,39*100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rates_schedule_20261126.txt (sha256 d36a011fa6b68928, offset 1132), in force: Rates Regulations 2016 Schedule para (1) non-resident individuals, consolidation read 26 Nov 2026; tax year 2026: "0–30,000 20% of excess over $0 30,001–50,000 $6,000 + 20% of excess over $30,000 50,001–270,000 $10,000 + 20% of excess over $50,000 270,001–300,000 $54,000 + 33% of excess over $270,000 300,001–350,000 $63,900 + 34% of excess over $300,000 350,001–400,000 $80,900 + 35% of excess over $350,000 400,001–450,000 $98,400 + 36% of excess over $400,000 450,001–500,000 $116,400 + 37% of excess over $450,". Reviewed.B. -/
theorem anchor_FjTax26_schedNonRes : FjTax26.schedNonRes = TaxKernel.Schedule.ofList [(0,20*100),(270000,33*100),(300000,34*100),(350000,35*100),(400000,36*100),(450000,37*100),(500000,38*100),(1000000,39*100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/exempt_schedule_20261126.txt (sha256 1867f61863eeb2d6, offset 12202), in force: Exempt Income Regulations 2016 Schedule Part 4 para (9)(a); 2026: "(9) Interest derived from a Bank— (a) by a senior citizen (55 years old or above)". Reviewed.B. -/
theorem anchor_FjTax26_seniorAge : FjTax26.seniorAge = 55 := by decide
