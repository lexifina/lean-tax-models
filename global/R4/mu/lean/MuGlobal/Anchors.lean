import MuGlobal.Consumption
import MuGlobal.Corporate
import MuGlobal.Property
import MuGlobal.RealProperty
import MuGlobal.Social
import MuGlobal.Y2026.Fsc
import MuGlobal.Y2026.Model
import MuGlobal.Y2026.Pit.Basic

/-!
# MuGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ITAConsolidated_20261211.txt (sha256 47561d70b23f4f78, offset 527462), in force: Income Tax Act 1995, MRA consolidation up to Finance Act 2026, First Schedule Part I (income year 2026-27): "PART I Chargeable income Rate of income tax % First 500,000 rupees 0 Next 500,000 rupees 10 Next 11 million rupees 20 Remainder 35". Reviewed. -/
theorem anchor_MuTax26_sched : MuTax26.sched = TaxKernel.Schedule.ofList [(0, 0), (500000, 1000), (500000 + 500000, 2000), (500000 + 500000 + 11000000, 3500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ITAConsolidated_20261211.txt (sha256 47561d70b23f4f78, offset 66411), in force: Income Tax Act 1995 s. 16C (3), MRA consolidation up to FA 2026: the individual FSC applies to income year 2025-26 only, so nil for 2026-27: "(3) The Fair Share Contribution shall be payable with respect to income derived by the individual for the income year commencing on 1 July 2025.". Reviewed. -/
theorem anchor_MuTax26_fscRate_2026 : MuTax26.fscRate = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_vat_act_mra_to_fa2026.txt (sha256 c852acc5587a0fea, offset 196660), in force: Value Added Tax Act 1998, MRA consolidation to Finance Act 2026 (held copy), s. 10 and Fourth Schedule: standard rate 15 %, in force 2026: "FOURTH SCHEDULE (section 10) Rate of VAT488* ... ... ... ... 15 per cent". Reviewed. -/
theorem anchor_MuGlobal_vatM_o4 : MuGlobal.vatM.standard = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_vat_act_mra_to_fa2026.txt (sha256 c852acc5587a0fea, offset 129928), in force: VAT Act 1998 s. 53N (1), (2) (a), MRA consolidation to Finance Act 2026: company fair share contribution 5 % of the whole chargeable income above Rs 24 million, in force 2026. Fixture: chargeable income 25,000,000 -> 25,000,000 x 5 % = 1,250,000; 24,000,000 -> nil: "every company having chargeable income exceeding 24 million rupees in an accounting year shall be liable to pay to the Director-General a fair share contribution as specified in subsection (2) or (3), as the case may be. (2) Subject to subsection (6), in the case of a company other than a bank, the fair share contribution specified in subsection (1) shall be at the rate of – (a) 5 per cent of its ". Reviewed. -/
theorem anchor_MuGlobal_fsc26_o4 : MuGlobal.Y2026.Fsc.due MuGlobal.Y2026.Fsc.fsc26 (MuGlobal.Y2026.Fsc.co 30000000 25000000) = [25000000 * 5 / 100] ∧ MuGlobal.Y2026.Fsc.due MuGlobal.Y2026.Fsc.fsc26 (MuGlobal.Y2026.Fsc.co 30000000 24000000) = [] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_mra_csg_social_contributions_20261127.txt (sha256 cf6a58b9ef905e23, offset 8407), in force: Social Contribution and Social Benefits Act 2021 s. 4 (1) (d)-(f), as published by MRA (fetched 27.11.2026), in force 2026: 10,000 -> 150; 20,000 x 90 % x 1.5 % = 270; 100,000 x 90 % x 3 % = 2,700: "Not Exceeding Rs 10,000 Rs 150 Exceeding Rs 10,000 but not exceeding Rs 50,000 1.5% of 90% of the net income for the month Minimum payable – Rs 150 Exceeding Rs 50,000 3% of 90%". Reviewed. -/
theorem anchor_MuGlobal_csgSelfMonthly_o4 : MuGlobal.Y2026.csgSelfMonthly 10000 = 150 ∧ MuGlobal.Y2026.csgSelfMonthly 20000 = 20000 * 9 / 10 * 15 / 1000 ∧ MuGlobal.Y2026.csgSelfMonthly 100000 = 100000 * 9 / 10 * 3 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_excise_act_mra_20261001.txt (sha256 967c443cb9df1bbb, offset 129204), in force: Excise Act 1994 First Schedule, MRA consolidation (held copy 1.10.2026), 2026 rates: 2203.00.19 Rs 58.10/l; 2203.00.99 Rs 80.65/l; 2208.30.90 Rs 2,705.70/l absolute alcohol; 2402.20.00 Rs 8,237 per thousand; 2710.19.50 Rs 4.22/l; 2710.19.19 Rs 9.87/l (all in the same file; first occurrence of each line = excise Part I): "2203.00.19 ---- Other L Specific Rs 58.10". Reviewed. -/
theorem anchor_MuGlobal_excises_o4 : MuGlobal.excises.map (·.perUnitNum) = [5810, 8065, 270570, 8237, 422, 987] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ITAConsolidated_20261211.txt (sha256 47561d70b23f4f78, offset 527750), in force: Income Tax Act 1995 s. 44 and First Schedule Part IV, MRA consolidation up to Finance Act 2026: company rate 15 %, in force 2026: "PART IV Rate of income tax 15 per cent". Reviewed. -/
theorem anchor_MuGlobal_it_o4 : MuGlobal.it.sched = TaxKernel.Schedule.flat (15 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ITAConsolidated_20261211.txt (sha256 47561d70b23f4f78, offset 566938), in force: Income Tax Act 1995 s. 111C and Sixth Schedule items 1 (interest 15), 2 (b) (royalties to a non-resident 15), 8 (services by a non-resident 10), MRA consolidation up to Finance Act 2026, in force 2026; dividends 0 = exempt (Second Schedule Part II Sub-Part B item 1 (a)), not a Sixth Schedule rate: "SIXTH SCHEDULE 1198* [Section 111C] DEDUCTION OF TAX AT SOURCE Amount or sum made available to the payee by way of - Rate of tax (%) 1 Interest payable by any person, other than by a bank or 15 non-bank deposit taking institution, under the Banking Act, to any person, other than a company resident in Mauritius 1199* 2 Royalties payable to - (a) a resident 10 15 (b) a non-resident 3 Rent payable to". Reviewed. -/
theorem anchor_MuGlobal_wht_o4 : MuGlobal.wht.rules.map (·.rateBp) = [15 * 100, 15 * 100, 10 * 100, 0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_registration_duty_act_mra.txt (sha256 75af85ff68ec7079, offset 141349), in force: Registration Duty Act 1804 First Schedule Part I paras I and J (both 5 %), MRA consolidation to Act 14 of 2026, in force 2026. Fixture purchase 1,000,000 -> 50,000: "I. Rate 5% 1. The adjudication, sale, resale". Reviewed. -/
theorem anchor_MuGlobal_regDuty_o4 : ((MuGlobal.regDuty.run [] MuGlobal.regDutyT []).map (·.due)) = [1000000 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_land_duties_taxes_act_mra.txt (sha256 fd7b18ed05349fd5, offset 106391), in force: Land (Duties and Taxes) Act 1984 s. 4 (4) and Second Schedule Part A (2), MRA consolidation to Act 14 of 2026, in force 2026. Fixtures 1,000,000 and 30,000,000 -> 50,000 and 1,500,000: "(2) Transfer other than under paragraph (a) 5 per cent". Reviewed. -/
theorem anchor_MuGlobal_ltt_o4 : ((MuGlobal.ltt.run [] MuGlobal.lttT []).map (·.due)) = [1000000 * 5 / 100, 30000000 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_stamp_duty_act1990_mra.txt (sha256 fabb5cfc17606c70, offset 4814), in force: Stamp Duty Act 1990 s. 3 (1), Schedule items 5 (Rs 700) and 6 (Rs 1,000), MRA consolidation, in force 2026: fixed 700 + 1,000 = 1,700: "5. Document witnessing transfer of property 700 6. Copy of document witnessing transfer of property for 1000". Reviewed. -/
theorem anchor_MuGlobal_transfers_o4 : (MuGlobal.RealProperty.transfers.map (fun l => l.rate.bands.map (·.fixed))) = [[700 + 1000]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_nsf_act1995_mra.txt (sha256 66b269504b6d92b0, offset 39265), in force: National Savings Fund Act 1995 First Schedule item 2 (c): employer 2.5 %, employee 1 % (MRA consolidation), in force 2026. Fixture cap 29,710 (MRA, from 1 July 2026), payroll 449,760 -> 12 x 29,710 x 2.5 % = 8,913: "(c) Any other employee 2.5% 1%". Reviewed. -/
theorem anchor_MuGlobal_nsfWithCap_o4 : (((MuGlobal.nsfWithCap 29710 "2026-27").run [] MuGlobal.nsfT []).map (·.due)) = [12 * 29710 * 25 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/GuideToEmployersNPFNSF.txt (sha256 41a3defb8c00287d, offset 10692), in force: NSF Act 1995 First Schedule item 2 (c) (employer 2.5 %) with the NPA monthly maximum wage Rs 28,570 published by MRA for 1 July 2025 - 30 June 2026 (Guide to Employers, Oct 2025). Fixture payroll 449,760 > cap 12 x 28,570 = 342,840 -> 342,840 x 2.5 % = 8,571: "Monthly 2,795 4,400 28,570". Reviewed. -/
theorem anchor_MuGlobal_nsf_o4 : ((MuGlobal.nsf.run [] MuGlobal.nsfT []).map (·.due)) = [12 * 28570 * 25 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_hrd_act2003_mra.txt (sha256 6843dfc57122b90b, offset 26396), in force: Human Resource Development Act 2003 s. 18 (2) and First Schedule (MRA consolidation), in force 2026. Fixture payroll 1,000,000 -> 1,000,000 x 1.5 % = 15,000: "FIRST SCHEDULE [Section 18 (2)] RATE OF LEVY One and a half per cent". Reviewed. -/
theorem anchor_MuGlobal_hrdLevy_o4 : ((MuGlobal.hrdLevy.run [] MuGlobal.hrdLevyT []).map (·.due)) = [1000000 * 15 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ITAConsolidated_20261211.txt (sha256 47561d70b23f4f78, offset 564396), in force: Income Tax Act 1995 Third Schedule Part I, MRA consolidation up to Finance Act 2026, income year 2026-27: "One dependent 110,000 Two dependents 190,000 Three dependents 275,000 Four or more dependents 355,000". Reviewed. -/
theorem anchor_MuTax26_depDeduction_o4 : MuTax26.depDeduction 1 = 110000 ∧ MuTax26.depDeduction 2 = 190000 ∧ MuTax26.depDeduction 3 = 275000 ∧ MuTax26.depDeduction 4 = 355000 ∧ MuTax26.depDeduction 7 = 355000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_nsf_act1995_mra.txt (sha256 66b269504b6d92b0, offset 10407), in force: NSF Act 1995 s. 5 (3) (nil at or below Rs 3,000 a month) and First Schedule item 2 (c) (employee 1 %), cap Rs 29,710 (MRA contributions page, from 1 July 2026). 3,001 x 1 % = 30.01 -> 30; 100,000 -> 29,710 x 1 % = 297.1 -> 297: "does not exceed 3,000 rupees". Reviewed. -/
theorem anchor_MuTax26_nsfMonthly_o4 : MuTax26.nsfMonthly 3000 = 0 ∧ MuTax26.nsfMonthly 3001 = 30 ∧ MuTax26.nsfMonthly 100000 = 297 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_mra_csg_social_contributions_20261127.txt (sha256 cf6a58b9ef905e23, offset 2307), in force: MRA, Social Contributions (mra.mu, fetched 27.11.2026; copied by A26 from exchange/law/MU + ARCHIVE_INDEX), applying Social Contribution and Social Benefits Act 2021 s. 4 (1) (a) (ii), (b) (ii) and First Schedule Part II (s. 4 untouched by the Finance Acts 2025 and 2026 in the exchange): employer 3 % to Rs 50,000 a month, 6 % above; guard fixtures 600 000 and 600 012 a year, one employee: "An employee, other than a Public Sector employee, earning a basic wage or salary or prescribed bonus NOT exceeding Rs 50,000 in a month 1.5 % 3 % An employee other than a Public Sector employee earning a basic wage or salary or prescribed bonus exceeding Rs 50,000 in a month 3 % 6 %". Reviewed. -/
theorem anchor_MuGlobal_csg_a26 : ((MuGlobal.csg.run [] { MuGlobal.csgT with year := 2026 } []).map (·.due)) = [600000 * 3 / 100] ∧ ((MuGlobal.csg.run [] { MuGlobal.csgU with year := 2026 } []).map (·.due)) = [600012 * 6 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_gn39-2020_wra_prgf_regulations_20261127.txt (sha256 ffaf60e7e0f1d20d, offset 8109), in force: Workers' Rights (Portable Retirement Gratuity Fund) Regulations 2020 (GN 39 of 2020), First Schedule Part III (Parts I-II: 4.5 % for SMEs from 1 January 2023) (MRA download, fetched 27.11.2026; copied by A26 + ARCHIVE_INDEX): guard fixture 200 000 a month -> 4.5 %: "PART III - IN RESPECT OF A WORKER EMPLOYED BY ANY OTHER EMPLOYER OTHER THAN AN SME SPECIFIED IN PARTS I AND II Rate of contribution by employer 4.5% of monthly remuneration". Reviewed. -/
theorem anchor_MuGlobal_prgf_rate_a26 : ((MuGlobal.prgf.run [] { MuGlobal.prgfT with year := 2026 } []).map (·.due)) = [2400000 * 45 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_workers_rights_act_2019_mra_to_act13-2026_20261127.txt (sha256 3b952a7c3f01de91, offset 186744), in force: Workers' Rights Act 2019 s. 87 (b) (MRA consolidation to Act 13 of 2026; copied by A26 + ARCHIVE_INDEX): a worker above Rs 200,000 a month is outside the PRGF; guard fixture 200 001 a month -> nil: "(b) does not include a worker drawing a monthly basic wage or salary of more than 200,000 rupees.". Reviewed. -/
theorem anchor_MuGlobal_prgf_cap_a26 : ((MuGlobal.prgf.run [] { MuGlobal.prgfU with year := 2026 } []).map (·.due)) = [0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mu_mra_csg_social_contributions_20261127.txt (sha256 cf6a58b9ef905e23, offset 2307), in force: MRA, Social Contributions (mra.mu, fetched 27.11.2026; saved by A26), applying SCSB Act 2021 s. 4 (1) (a) (i), (b) (i): employee 1.5 % to Rs 50,000 a month, 3 % above (50,000 -> 750; 50,001 -> 1,500): "An employee, other than a Public Sector employee, earning a basic wage or salary or prescribed bonus NOT exceeding Rs 50,000 in a month 1.5 % 3 % An employee other than a Public Sector employee earning a basic wage or salary or prescribed bonus exceeding Rs 50,000 in a month 3 % 6 %". Reviewed. -/
theorem anchor_MuTax26_csgMonthly_a26 : MuTax26.csgMonthly 50000 = 50000 * 15 / 1000 ∧ MuTax26.csgMonthly 50001 = 50001 * 3 / 100 := by decide
