import SgGlobal.Consumption
import SgGlobal.Corporate
import SgGlobal.Cover
import SgGlobal.Property
import SgGlobal.Y2026.Pit.Basic

/-!
# SgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita1947_sc2_20261213.txt (sha256 f2efca1446a3ad0a, offset 1647), in force: 2026: "TABLE 3 RATES OF TAX ON CHARGEABLE INCOME OF AN INDIVIDUAL FOR YEAR OF ASSESSMENT 2024 AND SUBSEQUENT YEARS OF ASSESSMENT Chargeable Income Rate of Tax For every dollar of the first $20,000 Nil For every dollar of the next $10,000 2% For every dollar of the next $10,000 3.5% For every dollar of the next $40,000 7% For every dollar of the next $40,000 11.5% For every dollar of the next $40,000 15% ". Reviewed. -/
-- provenance: statute (ITA 1947 Second Schedule Part A Table 3, YA 2024 and subsequent: "first $20,000 Nil ... next $10,000 2% ... next $10,000 3.5% ... next $40,000 7% ... 11.5% ... 15% ... 18% ... 19% ... 19.5% ... 20% ... next $180,000 22% ... next $500,000 23% ... exceeding $1,000,000 24%"; rates in basis points)
theorem anchor_SgTax26_sched_o5 : SgTax26.sched = TaxKernel.Schedule.ofList [(0, 0), (20000, 200), (20000 + 10000, 350), (20000 + 10000 + 10000, 700), (40000 + 40000, 1150), (80000 + 40000, 1500), (120000 + 40000, 1800), (160000 + 40000, 1900), (200000 + 40000, 1950), (240000 + 40000, 2000), (280000 + 40000, 2200), (320000 + 180000, 2300), (500000 + 500000, 2400)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita1947_sc2_20261213.txt (sha256 f2efca1446a3ad0a, offset 1647), in force: 2026: "TABLE 3 RATES OF TAX ON CHARGEABLE INCOME OF AN INDIVIDUAL FOR YEAR OF ASSESSMENT 2024 AND SUBSEQUENT YEARS OF ASSESSMENT Chargeable Income Rate of Tax For every dollar of the first $20,000 Nil For every dollar of the next $10,000 2% For every dollar of the next $10,000 3.5% For every dollar of the next $40,000 7% For every dollar of the next $40,000 11.5% For every dollar of the next $40,000 15% ". Reviewed. -/
-- provenance: statute (ITA 1947 Second Schedule Part A Table 3: band widths 20,000 / 10,000 / 10,000 / 40,000 x7 / 180,000 / 500,000, so edges at the cumulative sums up to "exceeding $1,000,000")
theorem anchor_SgTax26_schedEdges_o5 : SgTax26.schedEdges = [20000, 20000 + 10000, 30000 + 10000, 40000 + 40000, 80000 + 40000, 120000 + 40000, 160000 + 40000, 200000 + 40000, 240000 + 40000, 280000 + 40000, 320000 + 180000, 500000 + 500000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita1947_pr39a_20261213.txt (sha256 f6427fb488bb6ecd, offset 76962), in force: Income Tax Act 1947 (SSO current version as at 13 Dec 2026), YA 2026, s.39A: "for the year of assessment 2018 and every subsequent year of assessment, the total amount of all deductions allowable to any individual under section 39 must not exceed $80,000" -- text 80000 x 1 = 80000. Reviewed.B. -/
theorem anchor_SgTax26_reliefCap : SgTax26.reliefCap = 80000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita1947_sc5_20261213.txt (sha256 2aeb51690bea7c47, offset 76855), in force: Income Tax Act 1947 (SSO current version as at 13 Dec 2026), YA 2026, Fifth Schedule para 1: "the allowable deduction to an individual in respect of each of his or her eligible children is $4,000 for each child" -- text 4000 x 1 = 4000. Reviewed.B. -/
theorem anchor_SgTax26_qcrPerChild : SgTax26.qcrPerChild = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita1947_s39_20261213.txt (sha256 f35f3a46be1df9a8, offset 83807), in force: Income Tax Act 1947 (SSO current version as at 13 Dec 2026), YA 2026, s.39(2)(a): "or not more than $8,000 in that year (where the year of assessment is 2025 or any subsequent year of assessment)" -- text 8000 x 1 = 8000. Reviewed.B. -/
theorem anchor_SgTax26_spouseIncomeLimit : SgTax26.spouseIncomeLimit = 8000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cpf_rates_from1jan2026_20261213.txt (sha256 8cf6df334805ecac, offset 1441), in force: CPF Board Table 1 CPF contribution rates from 1 January 2026 (CPF Act 1953 First Schedule): "OW: Ordinary Wages (capped at OW ceiling of $8,000)" -- text 8000 x 1 = 8000. Reviewed.B. -/
theorem anchor_SgTax26_owCeiling : SgTax26.owCeiling = 8000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gsta_valid20250701.txt (sha256 e2b0b13f42c3b3ae, offset 72334), in force: Goods and Services Tax Act 1993 (2020 Rev. Ed.) s. 16 (3) (cb) as inserted by Act 35 of 2022: 9 % from 1 January 2024 (SSO informal consolidation, version in force from 1.7.2025; no later rate change held): "(cb) 9% from and including 1 January 2024". Reviewed. -/
theorem anchor_SgGlobal_Consumption_vat : SgGlobal.Consumption.vat.standard = 9 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sda1929_sc1_20261213.txt (sha256 34891b84b3159775, offset 70224), in force: Stamp Duties Act 1929 First Schedule Art. 3(bi) (instruments executed on or after 27 April 2023; SSO current version as at 13 Dec 2026): "is a foreigner, and none of the other joint grantees, transferees or lessees is a trustee (other than a trustee for a housing developer), or an entity (other than a housing developer) 60%". Reviewed.B. -/
-- SDA 1929 Sc1 Art 3(bi): (i) PR owning no property, 1st property 5% -> 500; (iii) citizen owning one, one property 20% -> 2000;
-- (x) citizen owning 2+ 30% -> 3000; (v) PR owning one 30% -> 3000; (xvi) PR owning 2+ 35% -> 3500; (xviii) foreigner 60% -> 6000; (xix) trustee/entity 65% -> 6500; citizen first property: no ABSD -> 0
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem anchor_SgGlobal_Cover_absdRate_o5b : SgGlobal.Cover.absdRate "citizen2" = 2000 ∧ SgGlobal.Cover.absdRate "citizen3" = 3000 ∧ SgGlobal.Cover.absdRate "pr1" = 500 ∧ SgGlobal.Cover.absdRate "pr2" = 3000 ∧ SgGlobal.Cover.absdRate "pr3" = 3500 ∧ SgGlobal.Cover.absdRate "foreigner" = 6000 ∧ SgGlobal.Cover.absdRate "entity" = 6500 ∧ SgGlobal.Cover.absdRate "trust" = 6500 ∧ SgGlobal.Cover.absdRate "citizen1" = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iras_property_tax_rates_20261213.txt (sha256 800ad0a71194ecc0, offset 31231), in force: IRAS Property Tax Rates page (Property Tax Act 1960 s.9 and the Minister's rates order), retrieved 13 Dec 2026; owner-occupier rates effective 1 Jan 2025 (current for 2026): "Owner-Occupier Tax Rates (Effective 1 Jan 2025) Annual Value ($) Tax rate effective from 1 Jan 2025 Property Tax Payable First $12,000 Next $28,000 0% 4% $0 $1,120 First $40,000 Next $10,000 - 6% $1,120 $600 First $50,000 Next $25,000 - 10% $1,720 $2,500 First $75,000 Next $10,000 - 14% $4,220 $1,400 First $85,000 Next $15,000 - 20% $5,620 $3,000 First $100,000 Next $40,000 - 26% $8,620 $10,400 Fi". Reviewed.B. -/
-- First $12,000 0%, next $28,000 4% (to 40,000), next $10,000 6% (to 50,000), next $25,000 10% (to 75,000), next $10,000 14% (to 85,000), next $15,000 20% (to 100,000), next $40,000 26% (to 140,000), above 32%
theorem anchor_SgGlobal_Property_ownerOccupiedRates_o5b : SgGlobal.Property.ownerOccupiedRates.bands.map (fun b => (b.lo, b.rate)) = [(0, 0), (12000, 400), (40000, 600), (50000, 1000), (75000, 1400), (85000, 2000), (100000, 2600), (140000, 3200)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iras_property_tax_rates_20261213.txt (sha256 800ad0a71194ecc0, offset 34336), in force: IRAS Property Tax Rates page (Property Tax Act 1960 s.9 and the Minister's rates order), retrieved 13 Dec 2026; non-owner-occupier residential rates effective 1 Jan 2024 (current for 2026): "Non-owner-occupier residential tax rates Annual Value ($) Effective 1 Jan 2024 Property Tax Payable First 30,000 Next $15,000 12% 20% $3,600 $3,000 First $45,000 Next $15,000 - 28% $6,600 $4,200 First $60,000 Above $60,000 - 36%". Reviewed.B. -/
-- First 30,000 12%, next 15,000 20% (to 45,000), next 15,000 28% (to 60,000), above 60,000 36%
theorem anchor_SgGlobal_Property_nonOwnerResidentialRates_o5b : SgGlobal.Property.nonOwnerResidentialRates.bands.map (fun b => (b.lo, b.rate)) = [(0, 1200), (30000, 2000), (45000, 2800), (60000, 3600)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iras_property_tax_reliefs_20261213.txt (sha256 9b9c1153acdd2cd2, offset 33358), in force: IRAS Property Tax Reliefs page, 2026 one-off rebate (1 Jan 2026 to 31 Dec 2026); 2025 rebate 20%/15% capped $1,000 on the same page: "The Government will provide a one-off Property Tax (PT) rebate of 15% for Owner-Occupied (OO) HDB flats, and 10%, capped at $500, for OO private residential properties in 2026.". Reviewed.B. -/
-- 2026: HDB 15% -> 1500, private 10% -> 1000; 2025 (same page): HDB 20% -> 2000, private 15% -> 1500; non-owner-occupied: none -> 0
theorem anchor_SgGlobal_Property_rebateBp_o5b : SgGlobal.Property.rebateBp 2026 "ownerOccupiedHdb" = 1500 ∧ SgGlobal.Property.rebateBp 2026 "ownerOccupiedPrivate" = 1000 ∧ SgGlobal.Property.rebateBp 2025 "ownerOccupiedHdb" = 2000 ∧ SgGlobal.Property.rebateBp 2025 "ownerOccupiedPrivate" = 1500 ∧ SgGlobal.Property.rebateBp 2026 "nonOwnerResidential" = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iras_property_tax_reliefs_20261213.txt (sha256 9b9c1153acdd2cd2, offset 33358), in force: IRAS Property Tax Reliefs page, 2026 one-off rebate; 2025: capped at $1,000 (same page): "The Government will provide a one-off Property Tax (PT) rebate of 15% for Owner-Occupied (OO) HDB flats, and 10%, capped at $500, for OO private residential properties in 2026.". Reviewed.B. -/
-- 2026 private capped at $500; 2025 private capped at $1,000; HDB uncapped (-1 = no cap)
theorem anchor_SgGlobal_Property_rebateCap_o5b : SgGlobal.Property.rebateCap 2026 "ownerOccupiedPrivate" = 500 ∧ SgGlobal.Property.rebateCap 2025 "ownerOccupiedPrivate" = 1000 ∧ SgGlobal.Property.rebateCap 2026 "ownerOccupiedHdb" = -1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sda1929_sc1_20261213.txt (sha256 34891b84b3159775, offset 23513), in force: Stamp Duties Act 1929 First Schedule Art. 3(a)(iv) (executed on or after 15 February 2023) and 3(bi)(iii),(xviii); SSO current version as at 13 Dec 2026: "(AE) for every dollar of the next $1,500,000 5% (AF) for every dollar exceeding $3,000,000 6%". Reviewed.B. -/
-- SDA 1929 Sc1 Art 3(a)(iv)(A): first $180,000 1%, next $180,000 2%, next $640,000 3%, next $500,000 4%, next $1,500,000 5%, exceeding $3,000,000 6%
-- -> thresholds 0/180000/360000/1000000/1500000/3000000, rates 100..600 bp; Art 3(bi)(iii) citizen owning one 20% -> 2000; (xviii) foreigner 60% -> 6000
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem anchor_SgGlobal_Property_bsd_o5b : SgGlobal.Property.bsd.sched.bands.map (fun b => (b.lo, b.rate)) = [(0, 100), (180000, 200), (360000, 300), (1000000, 400), (1500000, 500), (3000000, 600)] ∧ SgGlobal.Property.bsd.additionalBp = 2000 ∧ SgGlobal.Property.bsd.nonResidentBp = 6000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cpf_marates2026_20261211.txt (sha256 07592401b0df600c, offset 1), in force: Central Provident Fund Board, Table 1: MediSave Contribution Rates for SEPs (Non-Pensioners), applicable for 2026 (cpf.gov.sg MARates2026.pdf): above 6,000 to 12,000 4.00 / 4.50 / 5.00 / 5.25 %; 12,000-18,000 phased in by 480 + 0.16 (NTI - 12000) etc.; above 18,000 8 / 9 / 10 / 10.5 % (maximum 7,680 / 8,640 / 9,600 / 10,080); seven points: "Table 1: MediSave Contribution Rates for SEPs (Non-Pensioners) – Applicable for 2026 Age as at 1 January Net Trade Income 35 to below 45 45 to below 50 Below 35 Years 50 Years and above Years Years Above $6,000 to 4.00% 4.50% 5.00% 5.25% $12,000 Above $12,000 Phased in** from Phased in** from Phased in** from Phased in** from to $18,000 4.00% to 8.00% 4.50% to 9.00% 5.00% to 10.00% 5.25% to 10.50%". Reviewed. -/
theorem anchor_SgTax26_medisave26 : SgTax26.medisave26 30 10000 = 4 * 10000 / 100 ∧ SgTax26.medisave26 30 15000 = 480 + 16 * (15000 - 12000) / 100 ∧ SgTax26.medisave26 40 15000 = 540 + 18 * (15000 - 12000) / 100 ∧ SgTax26.medisave26 40 20000 = 9 * 20000 / 100 ∧ SgTax26.medisave26 30 100000 = 7680 ∧ SgTax26.medisave26 55 100000 = 10080 ∧ SgTax26.medisave26 46 6000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cpf_rates_from1jan2026_20261213.txt (sha256 8cf6df334805ecac, offset 466), in force: CPF Board Table 1 CPF contribution rates from 1 January 2026 (CPF Act 1953 First Schedule): "Max. of $2,960 * Max. of $1,600". Reviewed.B. -/
-- Table 1 employee maxima x 12 months: 1,600 x 12 = 19,200 (age 40); 1,440 x 12 = 17,280 (58); 400 x 12 = 4,800 (72); wages 6,000/yr = $500/month: Nil
theorem anchor_SgTax26_cpfAnnual_o5b : SgTax26.cpfAnnual 40 96000 = 19200 ∧ SgTax26.cpfAnnual 58 120000 = 17280 ∧ SgTax26.cpfAnnual 72 96000 = 4800 ∧ SgTax26.cpfAnnual 40 6000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cpf_rates_from1jan2026_20261213.txt (sha256 8cf6df334805ecac, offset 434), in force: CPF Board Table 1 CPF contribution rates from 1 January 2026 (CPF Act 1953 First Schedule): "[20% (OW)]* + 20% (AW)". Reviewed.B. -/
-- Table 1 employee share by age: 0.6/20%, 0.54/18%, 0.375/12.5%, 0.225/7.5%, 0.15/5% (basis points)
theorem anchor_SgTax26_cpfBand_o5b : SgTax26.cpfBand 55 = (2000, 6000) ∧ SgTax26.cpfBand 56 = (1800, 5400) ∧ SgTax26.cpfBand 60 = (1800, 5400) ∧ SgTax26.cpfBand 61 = (1250, 3750) ∧ SgTax26.cpfBand 65 = (1250, 3750) ∧ SgTax26.cpfBand 66 = (750, 2250) ∧ SgTax26.cpfBand 70 = (750, 2250) ∧ SgTax26.cpfBand 71 = (500, 1500) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cpf_rates_from1jan2026_20261213.txt (sha256 8cf6df334805ecac, offset 466), in force: CPF Board Table 1 CPF contribution rates from 1 January 2026 (CPF Act 1953 First Schedule): "Max. of $2,960 * Max. of $1,600". Reviewed.B. -/
-- Table 1, 55 & below: 20% (OW) capped at OW $8,000 -> max $1,600; at $3,333: floor(0.20 x 3,333) = floor(666.6) = 666
theorem anchor_SgTax26_cpfMonthly_o5b : SgTax26.cpfMonthly 12000 = 1600 ∧ SgTax26.cpfMonthly 3333 = 666 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cpf_rates_from1jan2026_20261213.txt (sha256 8cf6df334805ecac, offset 466), in force: CPF Board Table 1 CPF contribution rates from 1 January 2026 (CPF Act 1953 First Schedule): "Max. of $2,960 * Max. of $1,600". Reviewed.B. -/
-- Table 1 employee maxima at OW $8,000: $1,600 (55 & below), $1,440, $1,000, $600, $400; at TW $600 age 40: 0.6 x (600 - 500) = 60; TW $500: Nil
theorem anchor_SgTax26_cpfMonthlyAt_o5b : SgTax26.cpfMonthlyAt 40 8000 = 1600 ∧ SgTax26.cpfMonthlyAt 58 9000 = 1440 ∧ SgTax26.cpfMonthlyAt 62 8000 = 1000 ∧ SgTax26.cpfMonthlyAt 67 8000 = 600 ∧ SgTax26.cpfMonthlyAt 72 8000 = 400 ∧ SgTax26.cpfMonthlyAt 40 600 = 60 ∧ SgTax26.cpfMonthlyAt 40 500 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cpf_rates_from1jan2026_20261213.txt (sha256 8cf6df334805ecac, offset 466), in force: CPF Board Table 1 CPF contribution rates from 1 January 2026 (CPF Act 1953 First Schedule): "Max. of $2,960 * Max. of $1,600". Reviewed.B. -/
-- Table 1: employer share = total max - employee max, x 12: (2,960-1,600) x 12 = 16,320; (2,720-1,440) x 12 = 15,360; (2,000-1,000) x 12 = 12,000; (1,320-600) x 12 = 8,640; (1,000-400) x 12 = 7,200
theorem anchor_SgTax26_employerCpfAnnual_o5b : SgTax26.employerCpfAnnual 40 96000 = 16320 ∧ SgTax26.employerCpfAnnual 58 96000 = 15360 ∧ SgTax26.employerCpfAnnual 62 96000 = 12000 ∧ SgTax26.employerCpfAnnual 67 96000 = 8640 ∧ SgTax26.employerCpfAnnual 72 96000 = 7200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sg_iras_earned_income_relief_20261127.txt (sha256 cb6cf24659a34452, offset 30266), in force: IRAS, Earned Income Relief (iras.gov.sg, fetched 27.11.2026; copied by A25 from exchange/law/SG + ARCHIVE_INDEX; ITA 1947 s. 39 (2) (h)): maximum by age at 31 Dec of the previous year: below 55 $1,000, 55 to 59 $6,000, 60 and above $8,000: "Your age as of 31 Dec of the previous year Maximum amount claimable # Below 55 $1,000 55 to 59 $6,000 60 and above $8,000". Reviewed. -/
theorem anchor_SgTax26_eirMax_a25 : SgTax26.eirMax 54 = 1000 ∧ SgTax26.eirMax 55 = 6000 ∧ SgTax26.eirMax 59 = 6000 ∧ SgTax26.eirMax 60 = 8000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sg_iras_cit_rate_rebates_exemptions_20261127.txt (sha256 f909dfed22a45f95, offset 45184), in force: IRAS, Corporate Income Tax Rate, Rebates and Tax Exemption Schemes (iras.gov.sg, fetched 27.11.2026; copied by A25 from exchange/law/SG + ARCHIVE_INDEX; ITA 1947 s. 43 (1) (a), (6)): flat 17 %; partial tax exemption from YA 2020: 75 % of the first $10,000 and 50 % of the next $190,000 exempt, so 17 % x 25 % and 17 % x 50 % on those slices (the YA 2026 CIT rebate is outside this schedule): "YA 2020 onwards YA 2019 and before 75% exemption on the first $10,000 of normal chargeable income*; and A further 50% exemption on the next $190,000 of normal chargeable income*". Reviewed. -/
theorem anchor_SgGlobal_Corporate_cit_a25 : SgGlobal.Corporate.cit.sched = TaxKernel.Schedule.ofList [(0, 1700 * 25 / 100), (10000, 1700 * 50 / 100), (10000 + 190000, 1700)] := by decide
