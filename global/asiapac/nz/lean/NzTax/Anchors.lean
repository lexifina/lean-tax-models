import NzTax.Basic
import NzTax.Params

/-!
# NzTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nz_ita2007_sch_wb20260719.txt (sha256 d8d88dccfe9e39c8, offset 451328), in force: Income Tax Act 2007 (NZ) schedule 1 part A clause 2, legislation.govt.nz version as at 10 July 2026: "2 Taxable income: companies To the extent to which a company does not have a basic rate under clauses 3 to 9 , the basic rate of income tax for the company on each dollar of the company’s taxable income is 0.28 .". Reviewed. -/
theorem anchor_NzTax_companyRate : NzTax.companyRate = 28 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nz_ita2007_sch_wb20260719.txt (sha256 d8d88dccfe9e39c8, offset 450365), in force: Income Tax Act 2007 (NZ) Schedule 1, legislation.govt.nz version via an archived copy 19.7.2026 (in force 2026): Part A cl. 1 table 1 (from 31.7.2024, Taxation (Budget Measures) Act 2024): "Table 1 Row Range of dollar in taxable income Tax rate 1 $0 – $15,600 0.105 2 $15,601 – $53,500 0.175 3 $53,501 – $78,100 0.300 4 $78,101 – $180,000 0.330 5 $180,001 upwards 0.390". Reviewed. -/
theorem anchor_NzTax_sched2025 : NzTax.sched2025 = TaxKernel.Schedule.ofUpper [(15600 * 100, 105 * 10), (53500 * 100, 175 * 10), (78100 * 100, 300 * 10), (180000 * 100, 330 * 10)] (390 * 10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_md03_v20240401_nzlaw_547e875d1ab4.md (sha256 a538625985da07a2, offset 540), in force: Income Tax Act 2007 s MD 3(4) as at 1.4.2024 (Income Tax (Tax Credit) Order 2023), in force to 31.3.2026: family tax credit $7,524 eldest, $6,130 each other child: "**(a)** for the eldest dependent child for whom the person is a principal caregiver during the entitlement period, $7,524; and - **(b)** for each dependent child for whom the person is a principal caregiver during the entitlement period, other than the eldest dependent child, $6,130." -- text 7524 x 1 = 7524. Reviewed. -/
theorem anchor_NzTax_p2025_ftcEldest : (NzTax.p2025.ftcEldest) = 7524 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_md03_v20240401_nzlaw_547e875d1ab4.md (sha256 a538625985da07a2, offset 540), in force: Income Tax Act 2007 s MD 3(4) as at 1.4.2024 (Income Tax (Tax Credit) Order 2023), in force to 31.3.2026: family tax credit $7,524 eldest, $6,130 each other child: "**(a)** for the eldest dependent child for whom the person is a principal caregiver during the entitlement period, $7,524; and - **(b)** for each dependent child for whom the person is a principal caregiver during the entitlement period, other than the eldest dependent child, $6,130." -- text 6130 x 1 = 6130. Reviewed. -/
theorem anchor_NzTax_p2025_ftcOther : (NzTax.p2025.ftcOther) = 6130 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_md10_v20240731_nzlaw_f1f09fa95e6d.md (sha256 66f194b87191efb4, offset 388), in force: Income Tax Act 2007 s MD 10(3) as at 31.7.2024 (Taxation (Budget Measures) Act 2024), in force to 31.3.2026: in-work tax credit amount A $5,070, amount B $780 per child beyond 3: "**amount A** is $5,070: - **(b)** **amount B** is $780:" -- text 5070 x 1 = 5070. Reviewed. -/
theorem anchor_NzTax_p2025_iwtcBase : (NzTax.p2025.iwtcBase) = 5070 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_md10_v20240731_nzlaw_f1f09fa95e6d.md (sha256 66f194b87191efb4, offset 388), in force: Income Tax Act 2007 s MD 10(3) as at 31.7.2024 (Taxation (Budget Measures) Act 2024), in force to 31.3.2026: in-work tax credit amount A $5,070, amount B $780 per child beyond 3: "**amount A** is $5,070: - **(b)** **amount B** is $780:" -- text 780 x 1 = 780. Reviewed. -/
theorem anchor_NzTax_p2025_iwtcExtra : (NzTax.p2025.iwtcExtra) = 780 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_md13_v20220401_nzlaw_060c731e6f43.md (sha256 9d978ae0dafa969b, offset 933), in force: Income Tax Act 2007 s MD 13(3)(a)(ii) as at 1.4.2022, in force to 31.3.2026: family credit abatement 27 cents per dollar of family scheme income over $42,700: "or the sum of those incomes for the relationship period containing the entitlement period is more than $42,700" -- text 42700 x 1 = 42700. Reviewed. -/
theorem anchor_NzTax_p2025_wffAbateStart : (NzTax.p2025.wffAbateStart) = 42700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_md13_v20220401_nzlaw_060c731e6f43.md (sha256 9d978ae0dafa969b, offset 647), in force: Income Tax Act 2007 s MD 13(3)(a)(ii) as at 1.4.2022, in force to 31.3.2026: family credit abatement 27 cents per dollar of family scheme income over $42,700: "27 cents for each complete dollar of the excess" -- text 27 x 100 = 2700. Reviewed. -/
theorem anchor_NzTax_p2025_wffAbateRate : (NzTax.p2025.wffAbateRate) = 2700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_me01_v20240731_nzlaw_f1f09fa95e6d.md (sha256 928fa6af7fcc4cec, offset 499), in force: Income Tax Act 2007 s ME 1(3)(a) as at 31.7.2024, in force to 31.3.2026: minimum family tax credit prescribed amount $35,316 (net family scheme income): "**prescribed amount** is $35,316:" -- text 35316 x 1 = 35316. Reviewed. -/
theorem anchor_NzTax_p2025_mftcThreshold : (NzTax.p2025.mftcThreshold) = 35316 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_lc13_v20250330_nzlaw_de0426797e7f.md (sha256 c6c6d1f6001dfce4, offset 1544), in force: Income Tax Act 2007 s LC 13(4)-(5) as at 30.3.2025 (latest version), in force from 1.4.2025: IETC $520 from $24,000 of net income, abated 13 cents per dollar over $66,000: "equal to or more than $24,000, $520. Otherwise it is zero. ### Full year abatement - **(5)** *Full year abatement* is, if the person's net income is greater than $66,000 for the tax year, 13 cents for each complete dollar of the excess." -- text 24000 x 1 = 24000. Reviewed. -/
theorem anchor_NzTax_p2025_ietcFloor : (NzTax.p2025.ietcFloor) = 24000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_lc13_v20250330_nzlaw_de0426797e7f.md (sha256 c6c6d1f6001dfce4, offset 1544), in force: Income Tax Act 2007 s LC 13(4)-(5) as at 30.3.2025 (latest version), in force from 1.4.2025: IETC $520 from $24,000 of net income, abated 13 cents per dollar over $66,000: "equal to or more than $24,000, $520. Otherwise it is zero. ### Full year abatement - **(5)** *Full year abatement* is, if the person's net income is greater than $66,000 for the tax year, 13 cents for each complete dollar of the excess." -- text 520 x 1 = 520. Reviewed. -/
theorem anchor_NzTax_p2025_ietcMax : (NzTax.p2025.ietcMax) = 520 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_lc13_v20250330_nzlaw_de0426797e7f.md (sha256 c6c6d1f6001dfce4, offset 1544), in force: Income Tax Act 2007 s LC 13(4)-(5) as at 30.3.2025 (latest version), in force from 1.4.2025: IETC $520 from $24,000 of net income, abated 13 cents per dollar over $66,000: "equal to or more than $24,000, $520. Otherwise it is zero. ### Full year abatement - **(5)** *Full year abatement* is, if the person's net income is greater than $66,000 for the tax year, 13 cents for each complete dollar of the excess." -- text 66000 x 1 = 66000. Reviewed. -/
theorem anchor_NzTax_p2025_ietcAbateStart : (NzTax.p2025.ietcAbateStart) = 66000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_lc13_v20250330_nzlaw_de0426797e7f.md (sha256 c6c6d1f6001dfce4, offset 1544), in force: Income Tax Act 2007 s LC 13(4)-(5) as at 30.3.2025 (latest version), in force from 1.4.2025: IETC $520 from $24,000 of net income, abated 13 cents per dollar over $66,000: "equal to or more than $24,000, $520. Otherwise it is zero. ### Full year abatement - **(5)** *Full year abatement* is, if the person's net income is greater than $66,000 for the tax year, 13 cents for each complete dollar of the excess." -- text 13 x 100 = 1300. Reviewed. -/
theorem anchor_NzTax_p2025_ietcAbateRate : (NzTax.p2025.ietcAbateRate) = 1300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_lc13_v20250330_nzlaw_de0426797e7f.md (sha256 c6c6d1f6001dfce4, offset 1544), in force: Income Tax Act 2007 s LC 13(4)-(5) as at 30.3.2025: the credit is nil once 13 cents per dollar over $66,000 reaches $520, i.e. at $66,000 + 520 / 0,13 = $70,000: "equal to or more than $24,000, $520. Otherwise it is zero. ### Full year abatement - **(5)** *Full year abatement* is, if the person's net income is greater than $66,000 for the tax year, 13 cents for each complete dollar of the excess.". Reviewed. -/
theorem anchor_NzTax_p2025_ietcMaxIncome : NzTax.p2025.ietcMaxIncome = 66000 + 520 * 100 / 13 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_mg02_v20240401_nzlaw_547e875d1ab4.md (sha256 e33a9faebef545be, offset 360), in force: Income Tax Act 2007 s MG 2 as at 1.4.2024, in force to 31.3.2026: Best Start prescribed amount $3,838 per child: "*prescribed amount* is, for the dependent child, $3,838:" -- text 3838 x 1 = 3838. Reviewed. -/
theorem anchor_NzTax_p2025_bestStart : (NzTax.p2025.bestStart) = 3838 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_mg03_v20210330_nzlaw_4a58d1bece2c.md (sha256 afc9f010c6b9c9a0, offset 879), in force: Income Tax Act 2007 s MG 3 as at 30.3.2021, in force to 31.3.2026: Best Start abatement 21 cents per dollar over $79,000: "or the sum of those incomes for the relationship period containing the entitlement period is more than $79,000" -- text 79000 x 1 = 79000. Reviewed. -/
theorem anchor_NzTax_p2025_bestStartAbateStart : (NzTax.p2025.bestStartAbateStart) = 79000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_mg03_v20210330_nzlaw_4a58d1bece2c.md (sha256 afc9f010c6b9c9a0, offset 593), in force: Income Tax Act 2007 s MG 3 as at 30.3.2021, in force to 31.3.2026: Best Start abatement 21 cents per dollar over $79,000: "21 cents for each complete dollar of the excess" -- text 21 x 100 = 2100. Reviewed. -/
theorem anchor_NzTax_p2025_bestStartAbateRate : (NzTax.p2025.bestStartAbateRate) = 2100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_mk04_mirror.md (sha256 76f954fc47d4b748, offset 450), in force: Income Tax Act 2007 s MK 2 / MK 4, PCO consolidation via lexifina/new-zealand-law@386dbc93 (as amended 1 July 2025 by the Taxation (Budget Measures) Act 2025 ss 10, 13; MK 2 amended 31 March 2026); in force for the 2026-27 tax credit year. Conditions: age 16+ modelled; income <= $180,000 modelled (net income as taxable income); residence modelled (adultNonResident); withdrawal entitlement (c) approximated by age <= 64; part-year MK 4(3) not modelled.: "up to a maximum amount of $260.72". Reviewed. -/
-- provenance: statute (ITA 2007 s MK 4(2) 'up to a maximum amount of $260.72' = 26,072 cents)
theorem anchor_NzTax_kiwiSaverGovMaxCents_o6 : NzTax.kiwiSaverGovMaxCents = 26072 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_mk04_mirror.md (sha256 76f954fc47d4b748, offset 281), in force: Income Tax Act 2007 s MK 2 / MK 4, PCO consolidation via lexifina/new-zealand-law@386dbc93 (as amended 1 July 2025 by the Taxation (Budget Measures) Act 2025 ss 10, 13; MK 2 amended 31 March 2026); in force for the 2026-27 tax credit year. Conditions: age 16+ modelled; income <= $180,000 modelled (net income as taxable income); residence modelled (adultNonResident); withdrawal entitlement (c) approximated by age <= 64; part-year MK 4(3) not modelled.: "an amount equal to quarter of a person's total member credit contributions". Reviewed. -/
-- provenance: statute (ITA 2007 s MK 4(2) 'quarter of' = 25 cents per dollar)
theorem anchor_NzTax_kiwiSaverGovCentsPerDollar_o6 : NzTax.kiwiSaverGovCentsPerDollar = 25 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_mk02_mirror.md (sha256 d8536f118e070f58, offset 201), in force: Income Tax Act 2007 s MK 2 / MK 4, PCO consolidation via lexifina/new-zealand-law@386dbc93 (as amended 1 July 2025 by the Taxation (Budget Measures) Act 2025 ss 10, 13; MK 2 amended 31 March 2026); in force for the 2026-27 tax credit year. Conditions: age 16+ modelled; income <= $180,000 modelled (net income as taxable income); residence modelled (adultNonResident); withdrawal entitlement (c) approximated by age <= 64; part-year MK 4(3) not modelled.: "they must be 16 years or older". Reviewed. -/
-- provenance: statute (ITA 2007 s MK 2(1)(a) 'they must be 16 years or older')
theorem anchor_NzTax_kiwiSaverGovMinAge_o6 : NzTax.kiwiSaverGovMinAge = 16 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_mk02_mirror.md (sha256 d8536f118e070f58, offset 759), in force: Income Tax Act 2007 s MK 2 / MK 4, PCO consolidation via lexifina/new-zealand-law@386dbc93 (as amended 1 July 2025 by the Taxation (Budget Measures) Act 2025 ss 10, 13; MK 2 amended 31 March 2026); in force for the 2026-27 tax credit year. Conditions: age 16+ modelled; income <= $180,000 modelled (net income as taxable income); residence modelled (adultNonResident); withdrawal entitlement (c) approximated by age <= 64; part-year MK 4(3) not modelled.: "must be $180,000 or less". Reviewed. -/
-- provenance: statute (ITA 2007 s MK 2(1)(cc) 'must be $180,000 or less', dollars)
theorem anchor_NzTax_kiwiSaverGovIncomeCap_o6 : NzTax.kiwiSaverGovIncomeCap = 180000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_md03_mirror.md (sha256 9394792dae9862af, offset 778), in force: Income Tax Act 2007 ss MD 3(4), MD 13(2), ME 1(3), MG 2(2), PCO consolidation via lexifina/new-zealand-law@386dbc93 (amounts set by the Income Tax (Tax Credit) Order 2025, SL 2025/260, for the 2026-27 and later tax years; MD 13 threshold/rate by the Taxation (Budget Measures) Act 2025 from 1 April 2026). In force 2026-27. Conditions: principal caregiver, dependent child counts: input; entitlement-period apportionment: not modelled; shared care: not modelled. Not compared here: ACC earners' levy 1.75 % and $156,641 (Accident Compensation (Earners' Levy) Regulations; not in the mirror; legislation.govt.nz returned HTTP 202 with no body, acc.co.nz page empty on 2026-12-13).: "other than the eldest dependent child, $6,454". Reviewed. -/
-- provenance: statute (ITA 2007 s MD 3(4)(b) '$6,454', dollars)
theorem anchor_NzTax_p2026_ftcOther_o6 : NzTax.p2026.ftcOther = 6454 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_md03_mirror.md (sha256 9394792dae9862af, offset 624), in force: Income Tax Act 2007 ss MD 3(4), MD 13(2), ME 1(3), MG 2(2), PCO consolidation via lexifina/new-zealand-law@386dbc93 (amounts set by the Income Tax (Tax Credit) Order 2025, SL 2025/260, for the 2026-27 and later tax years; MD 13 threshold/rate by the Taxation (Budget Measures) Act 2025 from 1 April 2026). In force 2026-27. Conditions: principal caregiver, dependent child counts: input; entitlement-period apportionment: not modelled; shared care: not modelled. Not compared here: ACC earners' levy 1.75 % and $156,641 (Accident Compensation (Earners' Levy) Regulations; not in the mirror; legislation.govt.nz returned HTTP 202 with no body, acc.co.nz page empty on 2026-12-13).: "during the entitlement period, $7,921". Reviewed. -/
-- provenance: statute (ITA 2007 s MD 3(4)(a) '$7,921', dollars)
theorem anchor_NzTax_p2026_ftcEldest_o6 : NzTax.p2026.ftcEldest = 7921 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_md13_mirror.md (sha256 15b9c99e348c3a82, offset 625), in force: Income Tax Act 2007 ss MD 3(4), MD 13(2), ME 1(3), MG 2(2), PCO consolidation via lexifina/new-zealand-law@386dbc93 (amounts set by the Income Tax (Tax Credit) Order 2025, SL 2025/260, for the 2026-27 and later tax years; MD 13 threshold/rate by the Taxation (Budget Measures) Act 2025 from 1 April 2026). In force 2026-27. Conditions: principal caregiver, dependent child counts: input; entitlement-period apportionment: not modelled; shared care: not modelled. Not compared here: ACC earners' levy 1.75 % and $156,641 (Accident Compensation (Earners' Levy) Regulations; not in the mirror; legislation.govt.nz returned HTTP 202 with no body, acc.co.nz page empty on 2026-12-13).: "is more than $44,900, 27.5 cents for each complete dollar of the excess". Reviewed. -/
-- provenance: statute (ITA 2007 s MD 13 'more than $44,900', dollars)
theorem anchor_NzTax_p2026_wffAbateStart_o6 : NzTax.p2026.wffAbateStart = 44900 := by decide
-- provenance: statute (ITA 2007 s MD 13 '27.5 cents for each complete dollar' = 2750 bp)
theorem anchor_NzTax_p2026_wffAbateRate_o6 : NzTax.p2026.wffAbateRate = 2750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_me01_mirror.md (sha256 ae7aa6a2253714f8, offset 512), in force: Income Tax Act 2007 ss MD 3(4), MD 13(2), ME 1(3), MG 2(2), PCO consolidation via lexifina/new-zealand-law@386dbc93 (amounts set by the Income Tax (Tax Credit) Order 2025, SL 2025/260, for the 2026-27 and later tax years; MD 13 threshold/rate by the Taxation (Budget Measures) Act 2025 from 1 April 2026). In force 2026-27. Conditions: principal caregiver, dependent child counts: input; entitlement-period apportionment: not modelled; shared care: not modelled. Not compared here: ACC earners' levy 1.75 % and $156,641 (Accident Compensation (Earners' Levy) Regulations; not in the mirror; legislation.govt.nz returned HTTP 202 with no body, acc.co.nz page empty on 2026-12-13).: "amount** is $36,604". Reviewed. -/
-- provenance: statute (ITA 2007 s ME 1(3)(a) 'prescribed amount is $36,604', dollars)
theorem anchor_NzTax_p2026_mftcThreshold_o6 : NzTax.p2026.mftcThreshold = 36604 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_mg02_mirror.md (sha256 475b0741f337877b, offset 384), in force: Income Tax Act 2007 ss MD 3(4), MD 13(2), ME 1(3), MG 2(2), PCO consolidation via lexifina/new-zealand-law@386dbc93 (amounts set by the Income Tax (Tax Credit) Order 2025, SL 2025/260, for the 2026-27 and later tax years; MD 13 threshold/rate by the Taxation (Budget Measures) Act 2025 from 1 April 2026). In force 2026-27. Conditions: principal caregiver, dependent child counts: input; entitlement-period apportionment: not modelled; shared care: not modelled. Not compared here: ACC earners' levy 1.75 % and $156,641 (Accident Compensation (Earners' Levy) Regulations; not in the mirror; legislation.govt.nz returned HTTP 202 with no body, acc.co.nz page empty on 2026-12-13).: "for the dependent child, $4,041". Reviewed. -/
-- provenance: statute (ITA 2007 s MG 2(2)(a) 'prescribed amount is, for the dependent child, $4,041', dollars)
theorem anchor_NzTax_p2026_bestStart_o6 : NzTax.p2026.bestStart = 4041 := by decide
