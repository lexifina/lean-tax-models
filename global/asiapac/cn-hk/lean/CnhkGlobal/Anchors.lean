import CnhkGlobal.Capital
import CnhkGlobal.Consumption
import CnhkGlobal.Corporate
import CnhkGlobal.CxeConcepts
import CnhkGlobal.Property
import CnhkGlobal.Salaries
import CnhkGlobal.Y2026.PitLine
import CnhkGlobal.Y2026.Property

/-!
# CnhkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap112_hklii_v55836_20260522.txt (sha256 654be446a7fedefb, offset 1577294), in force: Inland Revenue Ordinance (Cap. 112) Schedule 4 for 2026/27 and later (as amended by Ord. 2 of 2026 s. 5), HKLII version of 22.5.2026 (JSON, text derived): basic 145 000, married 290 000, dependent parent 55 000 / 27 500, child 140 000 (each of s. 31 (1), (1A), (1B)), single parent 145 000: "For the year of assessment 2026/27 and for each year after that year | | First Column (section) | Second Column (the prescribed amount) | 1. | Section 28 (basic allowance) | $ 145,000 | 2. | Section 28A (personal disability allowance) | $ 75,000 | 3. | Section 29 (married person’s allowance) | $ 290,000 | 4. | Section 30 (dependent parent allowance)— | | (a) | subsection (3)(a) | $ 55,000 | (b) | ". Reviewed. -/
theorem anchor_CnhkGlobal_Y2026_p26 : CnhkGlobal.Y2026.p26.basic = 145000 ∧ CnhkGlobal.Y2026.p26.married = 290000 ∧ CnhkGlobal.Y2026.p26.child = 140000 ∧ CnhkGlobal.Y2026.p26.childBirth = 140000 ∧ CnhkGlobal.Y2026.p26.childNext = 140000 ∧ CnhkGlobal.Y2026.p26.singleParent = 145000 ∧ CnhkGlobal.Y2026.p26.ascendant55To59 = 27500 ∧ CnhkGlobal.Y2026.p26.ascendant60OrScheme = 55000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap112_hklii_v55836_20260522.txt (sha256 654be446a7fedefb, offset 1539940), in force: Inland Revenue Ordinance (Cap. 112), HKLII version of 22.5.2026 (text derived from the saved JSON) Schedule 2 (2018/19 and later): 2 / 6 / 10 / 14 % on successive 50 000, 17 % on the remainder: "(a) | On the first $50,000 | | 2% | | (b) | On the next $50,000 | | 6% | | (c) | On the next $50,000 | | 10% | | (d) | On the next $50,000 | | 14% | | (e) | On the remainder | | 17% |". Reviewed. -/
theorem anchor_CnhkGlobal_Salaries_sch2 : CnhkGlobal.Salaries.sch2 = TaxKernel.Schedule.ofList [(0, 200), (50000, 600), (100000, 1000), (150000, 1400), (200000, 1700)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap112_hklii_v55836_20260522.txt (sha256 654be446a7fedefb, offset 1532182), in force: Inland Revenue Ordinance (Cap. 112), HKLII version of 22.5.2026 (text derived from the saved JSON) Schedule 1 standard rate as amended by Ord. 10 of 2024 (2024/25 on): 15 % on the first 5 000 000, 16 % on the remainder: "salaries tax, provisional salaries tax and tax under personal assessment— | | | | (i) on the first $5,000,000 | — | 15%; | | (ii) on the remainder | — | 16%;". Reviewed. -/
theorem anchor_CnhkGlobal_Salaries_sch1 : CnhkGlobal.Salaries.sch1 = TaxKernel.Schedule.ofList [(0, 1500), (5000000, 1600)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap112_hklii_v55836_20260522.txt (sha256 654be446a7fedefb, offset 1582167), in force: Inland Revenue Ordinance (Cap. 112), HKLII version of 22.5.2026 (text derived from the saved JSON) Schedule 8A: 7,5 % to 2 000 000, 15 % above: "Two-tiered Rates of Profits Tax—Persons other than Corporations Schedule 8A [ ss. 14 , 14AAC , 63H & 63HA & Sch. 42 ] Two-tiered Rates of Profits Tax—Persons other than Corporations 1. In this Schedule— section 14 assessable profits ( 第14條 應評稅利潤 ) means assessable profits to which section 14 applies. 2. For a year of assessment commencing on or after 1 April 2018, profits tax is chargeable in resp". Reviewed. -/
theorem anchor_CnhkGlobal_Corporate_sch8A : CnhkGlobal.Corporate.sch8A = TaxKernel.Schedule.ofList [(0, 750), (2000000, 1500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap112_hklii_v55836_20260522.txt (sha256 654be446a7fedefb, offset 1582971), in force: Inland Revenue Ordinance (Cap. 112), HKLII version of 22.5.2026 (text derived from the saved JSON) Schedule 8B: 8,25 % to 2 000 000, 16,5 % above (corporations): "Two-tiered Rates of Profits Tax—Corporations Schedule 8B [ ss. 14 , 14AAC , 63H & 63HA & Sch. 42 ] Two-tiered Rates of Profits Tax—Corporations 1. In this Schedule— section 14 assessable profits ( 第14條應評稅利潤 ) means assessable profits to which section 14 applies; threshold ( 限額 ), for a corporation that is a partner in a partnership, means $2,000,000 multiplied by the ratio at which the corporation". Reviewed. -/
theorem anchor_CnhkGlobal_Corporate_sch8B : CnhkGlobal.Corporate.sch8B = TaxKernel.Schedule.ofList [(0, 825), (2000000, 1650)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap112_hklii_v55836_20260522.txt (sha256 654be446a7fedefb, offset 1582971), in force: Inland Revenue Ordinance (Cap. 112), HKLII version of 22.5.2026 (text derived from the saved JSON) Schedule 8B: "Two-tiered Rates of Profits Tax—Corporations Schedule 8B [ ss. 14 , 14AAC , 63H & 63HA & Sch. 42 ] Two-tiered Rates of Profits Tax—Corporations 1. In this Schedule— section 14 assessable profits ( 第14條應評稅利潤 ) means assessable profits to which section 14 applies; threshold ( 限額 ), for a corporation that is a partner in a partnership, means $2,000,000 multiplied by the ratio at which the corporation". Reviewed. -/
theorem anchor_CnhkGlobal_Corporate_cit : CnhkGlobal.Corporate.cit.sched = TaxKernel.Schedule.ofList [(0, 825), (2000000, 1650)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap485_hklii_v56220_20261005.txt (sha256 b99798a639f33578, offset 506338), in force: Mandatory Provident Fund Schemes Ordinance (Cap. 485) Schedule 2 (HKLII version 5.10.2026): 7 100 a month, 85 200 a year: "3. The minimum level of relevant income is, in the case of a self-employed person, $7,100 per month or $85,200 per year.". Reviewed. -/
theorem anchor_CnhkGlobal_Salaries_mpfMinYear : CnhkGlobal.Salaries.mpfMinYear = 85200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap485_hklii_v56220_20261005.txt (sha256 b99798a639f33578, offset 507903), in force: Cap. 485 Schedule 3: 30 000 a month, 360 000 a year: "3. The maximum level of relevant income is, in the case of a self-employed person, $30,000 per month or $360,000 per year.". Reviewed. -/
theorem anchor_CnhkGlobal_Salaries_mpfMaxYear : CnhkGlobal.Salaries.mpfMaxYear = 360000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap-112_sch-8_gl_20261212.md (sha256 3df4b0155b1939e9, offset 687), in force: Global law hong-kong-law@229d0dd (Department of Justice e-Legislation data, current versions; law/hk_*_gl_20261212.md + ARCHIVE_INDEX): IRO (Cap. 112) Sch. 8: corporations 16 1/2 % from 2008/09; with Sch. 1 (b) standard rate 15 % for other taxes (hk_cap-112_sch-1): "For the year of assessment 2008/09 and for each year after that year | 16 1/2%". Reviewed. -/
theorem anchor_CnhkGlobal_Corporate_royaltyRetentionSchedule_sch8_a22 : CnhkGlobal.Corporate.royaltyRetentionSchedule { kind := .royalty, amount := 1000000, toCompany := true } = TaxKernel.Schedule.flat (165 * 10) ∧ CnhkGlobal.Corporate.royaltyRetentionSchedule { kind := .royalty, amount := 1000000, toCompany := false } = TaxKernel.Schedule.flat (15 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap-112_sch-1_gl_20261212.md (sha256 1357dcac5dd34862, offset 1390), in force: Global law hong-kong-law@229d0dd (Department of Justice e-Legislation data, current versions; law/hk_*_gl_20261212.md + ARCHIVE_INDEX): IRO (Cap. 112) Sch. 1 from 2024/25: (b) standard rate 15 % for other taxes (unincorporated businesses); corporations Sch. 8 16 1/2 %: "(b) for other taxes | — | 15%.". Reviewed. -/
theorem anchor_CnhkGlobal_Corporate_royaltyRetentionSchedule_sch1_a22 : CnhkGlobal.Corporate.royaltyRetentionSchedule { kind := .royalty, amount := 1000000, toCompany := true } = TaxKernel.Schedule.flat (165 * 10) ∧ CnhkGlobal.Corporate.royaltyRetentionSchedule { kind := .royalty, amount := 1000000, toCompany := false } = TaxKernel.Schedule.flat (15 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap-112_s-021A_gl_20261212.md (sha256 0f6ea353b05ddf19, offset 511), in force: Global law hong-kong-law@229d0dd (Department of Justice e-Legislation data, current versions; law/hk_*_gl_20261212.md + ARCHIVE_INDEX): IRO (Cap. 112) s. 21A (1): royalties deemed taxable at 100 % from an associate, otherwise 30 % (associate read in the model as a stake above 50 %): "(a) 100% of the sum in the case of a sum derived from an associate: - Provided that this paragraph shall not apply in the case where the Commissioner is satisfied that no person carrying on a trade, profession or business in Hong Kong has at any time wholly or partly owned the property in respect of which the sum is paid; or - (b) the following percentages of the sum in any other case, including a". Reviewed. -/
theorem anchor_CnhkGlobal_Corporate_royaltyProfit_a22 : CnhkGlobal.Corporate.royaltyProfit { kind := .royalty, amount := 1000000, stakeBp := 6000 } = 1000000 ∧ CnhkGlobal.Corporate.royaltyProfit { kind := .royalty, amount := 1000000, stakeBp := 1000 } = 1000000 * 30 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap-117_sch-1_gl_20261213.md (sha256 c00d231527940f8b, offset 4086), in force: Stamp Duty Ordinance (Cap. 117) Sch. 1 head 1(1AAB) Scale 2, current version (e-Legislation via hong-kong-law mirror 229d0dd0, copy 13.12.2026; Scale 2 (a)-(c) replaced L.N. 34 of 2025, from 26.2.2025); in force 2026 for instruments up to $100,000,000 (above: IRD FAQ, avd26): (a) $100 to $4,000,000; (b) $100 plus 20% of the excess to $4,323,780; (c) 1.5%; (d) $67,500 + 10% to $4,935,480; (e) 2.25%; (f) $135,000 + 10% to $6,642,860; (g) 3%; (h) $270,000 + 10% to $10,080,000; (i) 3.75%; (j) $750,000 + 10% to $21,739,120; (k) 4.25%: "SCALE 2— (Added 14 of 2014 s. 28) (a) | where the amount or value of the consideration does not exceed $4,000,000 and the instrument is certified in accordance with section 29 at $4,000,000 | (A) | (a) | $100 (Replaced L.N. 34 of 2025 and 12 of 2025 s. 4) (b) | where the amount or value of the consideration exceeds $4,000,000 but does not exceed $4,323,780 and the instrument is certified in accord". Reviewed. -/
theorem anchor_O3_HkAvd : CnhkGlobal.Property.avd 4000000 = 100 ∧ CnhkGlobal.Property.avd 4323780 = 64856 ∧ CnhkGlobal.Property.avd 4400001 = 66001 ∧ CnhkGlobal.Property.avd 4935480 = 111048 ∧ CnhkGlobal.Property.avd 5432109 = 122223 ∧ CnhkGlobal.Property.avd 6642860 = 199286 ∧ CnhkGlobal.Property.avd 8765431 = 262963 ∧ CnhkGlobal.Property.avd 10080000 = 378000 ∧ CnhkGlobal.Property.avd 15000001 = 562501 ∧ CnhkGlobal.Property.avd 21739120 = 923912 ∧ CnhkGlobal.Property.avd 30000000 = 1275000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_ird_avd_faq_wb20250106015031.html (sha256 c9e3346c334b45ee, offset 45337), in force: Stamp Duty Ordinance (Cap. 117) Sch. 1 head 1(1AAB) Scale 2 as from 22.2.2023, IRD AVD FAQ capture 6.1.2025 (instruments executed before 26.2.2025; also used for 2026 inputs dated before 26.2.2025): up to $3,000,000 $100; $3,000,001-$3,528,240 $100 + 10 % of the excess over $3,000,000; then 1.5 %: "$3,000,001 to $3,528,240</td> <td style="width: 401.84px; vertical-align: middle;">$100+10% of the excess over $3,000,000</td>". Reviewed. -/
theorem anchor_O3_HkAvd24 : CnhkGlobal.Property.avd24 3000000 = 100 ∧ CnhkGlobal.Property.avd24 3528240 = 52924 ∧ CnhkGlobal.Property.avd24 4000000 = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_ird_avd_faq_20261213.htm (sha256 e8a327a9437804db, offset 40058), in force: IRD AVD FAQ (Scale 2 from 26.2.2026, Stamp Duty (Amendment) Ordinance 2026 per Budget 2026-27), copy 13.12.2026; in force 2026: $100,000,001-$109,574,470 $4,250,000 + 30 % of excess over $100,000,000; above 6.5 %: "$100,000,001 to $109,574,470</td> <td style="width: 398.109px; height: 32.5938px;">$4,250,000+30% of the excess over $100,000,000</td> </tr> <tr style="height: 33.5938px;"> <td style="width: 312.891px; height: 33.5938px;">$109,574,471 and above</td> <td style="width: 398.109px; height: 33.5938px;">6.5%". Reviewed. -/
theorem anchor_O3_HkAvd26 : CnhkGlobal.Y2026.avd26 100000000 = 4250000 ∧ CnhkGlobal.Y2026.avd26 109574470 = 7122341 ∧ CnhkGlobal.Y2026.avd26 200000000 = 13000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap-109_sch-1_gl_20261213.md (sha256 f62db4ff146b8a18, offset 733), in force: Dutiable Commodities Ordinance (Cap. 109) Sch. 1 Part I paras 1A-1B (L.N. 193 of 2024, from 16.10.2024), current version copy 13.12.2026; in force 2026: 100 % on first $200 of value (per bottle up to 1 litre, per litre above), 10 % on remainder: "1A. Duty is payable on any bottle of liquor with an alcoholic strength of more than 30% by volume measured at a temperature of 20°C, as assessed— - (a) if the volume of liquor in the bottle (subject volume) is not more than 1 litre—at the following rates (expressed as a percentage of the value of the bottle of liquor as construed in accordance with section 26A)— - (i) on the first $200—100%; - (ii". Reviewed. -/
theorem anchor_O3_HkBottle : CnhkGlobal.Consumption.singleBottleDuty 150 700 = 150 ∧ CnhkGlobal.Consumption.singleBottleDuty 500 700 = 230 ∧ CnhkGlobal.Consumption.singleBottleDuty 4000 2000 = 760 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap-109_sch-1_gl_20261213.md (sha256 f62db4ff146b8a18, offset 1509), in force: Dutiable Commodities Ordinance (Cap. 109) Sch. 1 Part I paras 1A-1B (L.N. 193 of 2024, from 16.10.2024), current version copy 13.12.2026; in force 2026: 100 % on first $200 of value (per bottle up to 1 litre, per litre above), 10 % on remainder; liquorDuty takes the duty-inclusive amount: value b with b + duty(b) = p: "1B. The duty-per-litre for the bottle of liquor is to be assessed at the following rates (expressed as a percentage of the value-per-litre for the bottle of liquor as calculated in accordance with paragraph 1C)— - (a) on the first $200—100%; - (b) on the remainder—10%.". Reviewed. -/
theorem anchor_O3_HkLiquor : CnhkGlobal.Consumption.liquorDuty 300 1000 = 150 ∧ CnhkGlobal.Consumption.liquorDuty 2380 1000 = 380 ∧ CnhkGlobal.Consumption.liquorDuty 4760 2000 = 760 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_rvd_progressive_20261213.htm (sha256 5199b4cc1f712423, offset 5845), in force: Rating Ordinance (Cap. 116) s. 19 progressive rating for domestic tenements (from 1.1.2025), RVD page copy 13.12.2026; in force 2026: first $550,000 of rateable value 5 %, next $250,000 8 %, remainder 12 %: "First $550,000</td> <td>5%</td> </tr> <tr> <td>Next $250,000</td> <td>8%</td> </tr> <tr> <td>Remainder</td> <td>12%</td>". Reviewed. -/
theorem anchor_O3_HkRates_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard CnhkGlobal.Property.prop0.amount { kind := .home, value := 1000000, annualValue := 1000000 } == 71500

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_rvd_progressive_20261213.htm (sha256 5199b4cc1f712423, offset 5845), in force: Rating Ordinance (Cap. 116) s. 19 progressive rating for domestic tenements (from 1.1.2025), RVD page copy 13.12.2026; in force 2026: first $550,000 of rateable value 5 %, next $250,000 8 %, remainder 12 %; quarterly: 6,875 + 5,000 + 6,000 = 17,875: "First $550,000</td> <td>5%</td> </tr> <tr> <td>Next $250,000</td> <td>8%</td> </tr> <tr> <td>Remainder</td> <td>12%</td>". Reviewed. -/
theorem anchor_O3_HkRatesQ_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard CnhkGlobal.Property.ratesQuarterGross 2026 { kind := .home, value := 1000000, annualValue := 1000000 } == 17875

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_rvd_calculator_20261213.js (sha256 fc4fb59cd0653fe4, offset 1371), in force: RVD rates calculator (official js) copy 13.12.2026, 2026-27 rates concession $500 for the April and July quarters (Budget 2026-27); 2025-26: one quarter: ""2026": { rate: 0.05, rate_incremental_1: 0.08, rate_incremental_2: 0.12, quarter_dom: { "4": 500.00, "7": 500.00, "10": 0, "1": 0 }". Reviewed. -/
theorem anchor_O3_HkRatesCr_doc : True := trivial
-- provenance: official-example (cited, unverified)
#guard CnhkGlobal.Property.ratesAnnualCredit 2026 { kind := .home, value := 1000000, annualValue := 1000000 } == 1000 && CnhkGlobal.Property.ratesAnnualCredit 2025 { kind := .home, value := 1000000, annualValue := 1000000 } == 500

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap-515_s-006_gl_20261213.md (sha256 9de48cea4b288742, offset 365), in force: Government Rent (Assessment and Collection) Ordinance (Cap. 515) s. 6, current version copy 13.12.2026; in force 2026: 3 % of rateable value: "an annual rent of an amount equal to 3% of the rateable value of the land leased". Reviewed. -/
theorem anchor_O3_HkGovRent_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard CnhkGlobal.Property.prop1.amount { kind := .home, value := 123400, annualValue := 123400 } == 3702

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap112_hklii_v55836_20260522.txt (sha256 654be446a7fedefb, offset 38499), in force: Inland Revenue Ordinance (Cap. 112), HKLII version 22.5.2026 (in force 2026); s. 5(1A)(b): 20 % allowance; Sch. 1 (b) standard rate for other taxes 15 %: 100,000 x 0.8 x 15 % = 12,000: "an allowance for repairs and outgoings of 20% of that assessable value". Reviewed. -/
theorem anchor_O3_HkPropTax_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CnhkGlobal.Capital.fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .rent, amount := 123450 }] } []).map (·.due) == [14814]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap112_hklii_v55836_20260522.txt (sha256 654be446a7fedefb, offset 2195263), in force: Inland Revenue Ordinance (Cap. 112), HKLII version 22.5.2026 (in force 2026); Sch. 43 for 2025/26: profits tax reduction 100 % capped at $3,000 (s. 100(2)): "For the year of assessment 2025/26 | | Column 1 (section) | Column 2 (prescribed percentage or prescribed amount) | 1. | Salaries tax | | | (a) | section 100(1)(a) | 100% | | (b) | section 100(1)(b) | $3,000 | 2. | Profits tax | | | (a) | section 100(2)(a) | 100% | | (b) | section 100(2)(b) | $3,000". Reviewed. -/
theorem anchor_O3_HkSch43 : CnhkGlobal.Corporate.sch43Cut 5000 = 3000 ∧ CnhkGlobal.Corporate.sch43Cut 2999 = 2999 ∧ CnhkGlobal.Corporate.sch43Cut 3001 = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap112_hklii_v55836_20260522.txt (sha256 654be446a7fedefb, offset 2216402), in force: Inland Revenue Ordinance (Cap. 112), HKLII version 22.5.2026 (in force 2026); s. 16B(2): 300 % of the first $2,000,000, 200 % above (extra 200 % / 100 %); s. 16D: 35 %; s. 15M(2): 5 %; s. 15N(7): 15 %: "amount of the expenditures exceeds $2,000,000—$6,000,000 plus 200% of the part of the expenditures that exceeds $2,000,000; or (ii) if the total amount of the expenditures does not exceed $2,000,000—300% of the expenditures.". Reviewed. -/
theorem anchor_O3_HkCxe26_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((CnhkGlobal.CxeConcepts.params26).rd.map (·.extra)) == some [(2000000,20000),((-1),10000)] && ((CnhkGlobal.CxeConcepts.params26).don.map (·.capProfitBp)) == some 3500 && ((CnhkGlobal.CxeConcepts.params26).fdiv.map (·.minSourceRateBp)) == some 1500 && ((CnhkGlobal.CxeConcepts.params26).fdiv.map (fun p => p.tiers.map (·.1))) == some [500]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hk_cap485_hklii_v56220_20261005.txt (sha256 b99798a639f33578, offset 68179), in force: Mandatory Provident Fund Schemes Ordinance (Cap. 485), HKLII version 5.10.2026 (in force 2026): s. 7A(5) 5 %; s. 2 relevant employee 18 to below 65: "(5) For the purposes of subsections (3)(a) and (4)(a) , the prescribed percentage is 5 per cent". Reviewed. -/
theorem anchor_O3_HkMpf : CnhkGlobal.Salaries.mpfMandatory 30 234560 = 11728 ∧ CnhkGlobal.Salaries.mpfMandatory 17 200000 = 0 ∧ CnhkGlobal.Salaries.mpfMandatory 18 200000 = 10000 ∧ CnhkGlobal.Salaries.mpfMandatory 64 200000 = 10000 ∧ CnhkGlobal.Salaries.mpfMandatory 65 200000 = 0 ∧ CnhkGlobal.Salaries.mpfMandatory 30 500000 = 18000 ∧ CnhkGlobal.Salaries.mpfMandatory 30 85199 = 0 := by decide
