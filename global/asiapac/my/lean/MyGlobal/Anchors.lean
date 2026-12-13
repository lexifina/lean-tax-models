import MyGlobal.Capital
import MyGlobal.Consumption
import MyGlobal.Corporate
import MyGlobal.CxxConcepts
import MyGlobal.EstablishmentRebate
import MyGlobal.Property
import MyGlobal.Residence
import MyGlobal.Social
import MyGlobal.Y2026.Property

/-!
# MyGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 644965), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; Schedule 1 Part I para 2 (1): 24 per cent from YA 2016: "2. (1) Subject to paragraph 3, income tax shall be charged for a year of assessment on the chargeable income of— (a) a company other than a company to which paragraph 2A applies; (b) (Deleted by Act 578). 416 Laws of Malaysia ACT 53 (c) a trust body; (d) an executor of an estate of a deceased individual who was domiciled outside Malaysia at the time of his death; (e) a receiver with respect to who". Reviewed. -/
theorem anchor_MyGlobal_Corporate_cit : MyGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (24 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 644673), in force: Income Tax Act 1967 reprint as at 1.11.2023, Schedule 1 Part I para 1A: non-resident individuals 30 per cent (no later amendment held): "1A. Except where paragraph 2 provides otherwise, income tax shall be charged for a year of assessment on the chargeable income of a person (other than a company) not resident for the basis year for that year of assessment at the rate of 30 per cent on every ringgit of the chargeable income.". Reviewed. -/
theorem anchor_MyGlobal_CxxConcepts_nr : (match (MyGlobal.CxxConcepts.nr "2026").kind with | .flat r => decide (r = 30 * 100) | _ => false) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rpgta1976_sch5_gl_20261212.md (sha256 1e203a6c96d9f01a, offset 65), in force: Real Property Gains Tax Act 1976 [Act 169] Schedule 5 (AGC reprint as at 2026-01-01, Global law malaysia-law@03fb5e2; law/rpgta1976_sch5_gl_20261212.md + ARCHIVE_INDEX): Part I: 30 % within three years, 20 % in the fourth, 15 % in the fifth, nil from the sixth (months in the model): "Except where Part II or Part III is applicable, the following rates of tax shall apply: Disposal within three years after the 30 per cent date of acquisition of the chargeable asset Disposal in the fourth year after the date 20 per cent of acquisition of the chargeable asset Disposal in the fifth year after the date 15 per cent of acquisition of the chargeable asset Disposal in the sixth year afte". Reviewed. -/
theorem anchor_MyGlobal_Capital_rpgtRate_a22 : MyGlobal.Capital.rpgtRate 36 = 30 * 100 ∧ MyGlobal.Capital.rpgtRate 37 = 20 * 100 ∧ MyGlobal.Capital.rpgtRate 48 = 20 * 100 ∧ MyGlobal.Capital.rpgtRate 49 = 15 * 100 ∧ MyGlobal.Capital.rpgtRate 60 = 15 * 100 ∧ MyGlobal.Capital.rpgtRate 61 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rpgta1976_sch5_gl_20261212.md (sha256 1e203a6c96d9f01a, offset 541), in force: Real Property Gains Tax Act 1976 [Act 169] Schedule 5 (AGC reprint as at 2026-01-01, Global law malaysia-law@03fb5e2; law/rpgta1976_sch5_gl_20261212.md + ARCHIVE_INDEX): Part II (company incorporated in Malaysia): 30 / 20 / 15 %, 10 % from the sixth year: "In the case where the disposer is a company incorporated in Malaysia or a trustee of a trust or body of persons registered under any written law in Malaysia the following rates of tax shall apply: Disposal within three years after the 30 per cent date of acquisition of the chargeable asset Disposal in the fourth year after the date 20 per cent of acquisition of the chargeable asset Disposal in the". Reviewed. -/
theorem anchor_MyGlobal_Capital_rpgtRatePartII_a22 : MyGlobal.Capital.rpgtRatePartII 36 = 30 * 100 ∧ MyGlobal.Capital.rpgtRatePartII 48 = 20 * 100 ∧ MyGlobal.Capital.rpgtRatePartII 60 = 15 * 100 ∧ MyGlobal.Capital.rpgtRatePartII 61 = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rpgta1976_sch5_gl_20261212.md (sha256 1e203a6c96d9f01a, offset 1355), in force: Real Property Gains Tax Act 1976 [Act 169] Schedule 5 (AGC reprint as at 2026-01-01, Global law malaysia-law@03fb5e2; law/rpgta1976_sch5_gl_20261212.md + ARCHIVE_INDEX): Part III (non-citizen non-PR, foreign company): 30 % within five years, 10 % thereafter: "Disposal within five years after the date 30 per cent of acquisition of the chargeable asset Disposal in the sixth year after the date 10 per cent of acquisition of the chargeable asset or thereafter 111". Reviewed. -/
theorem anchor_MyGlobal_Capital_rpgtRatePartIII_a22 : MyGlobal.Capital.rpgtRatePartIII 60 = 30 * 100 ∧ MyGlobal.Capital.rpgtRatePartIII 61 = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stampact1949_sch1_gl_20261212.md (sha256 61dfddc36c1f72d4, offset 11534), in force: Stamp Act 1949 [Act 378] First Schedule item 32 (a) (AGC reprint in force 2026-01-01, Global law malaysia-law@03fb5e2; law/stampact1949_sch1_gl_20261212.md + ARCHIVE_INDEX): RM1 / 2 / 3 / 4 per RM100 to 100 000 / 500 000 / 1 000 000 / above: "(i) RM1.00 on the first RM100,000; (ii) RM2.00 on any amount in excess of RM100,000 but not exceeding RM500,000; (iii) RM3.00 on any amount in excess of RM500,000 but not exceeding RM1,000,000; Item Description of Instrument Proper Stamp Duty (iv) RM4.00 on any amount in excess of RM1,000,000.". Reviewed. -/
theorem anchor_MyGlobal_Property_duty0_a22 : MyGlobal.Property.duty0.amount { kind := .home, price := 2000000 } = 100000 / 100 * 1 + 400000 / 100 * 2 + 500000 / 100 * 3 + 1000000 / 100 * 4 ∧ MyGlobal.Property.duty0.amount { kind := .home, price := 300000 } = 100000 / 100 * 1 + 200000 / 100 * 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_act53_online2026_agc_20261127.txt (sha256 fd880f1835ec5516, offset 922102), in force: Income Tax Act 1967 [Act 53], Online Version of Updated Text of Reprint as at 1 January 2026 (latest amendment Act 875; lom.agc.gov.my, copied by A24 from exchange/law/MY + ARCHIVE_INDEX): Schedule 1 Part XXII para. 1: 2 per cent on dividends of an individual in excess of one hundred thousand ringgit: "PART XXII 1. Notwithstanding Part I, income tax shall be charged upon the income of an individual which consists of dividend paid, credited or distributed, whether in monetary form or otherwise, by a company, and the dividend is deemed by virtue of section 14 to be derived from Malaysia, in excess of one hundred thousand ringgit at the rate of 2 per cent on every ringgit of the chargeable income i". Reviewed. -/
theorem anchor_MyGlobal_Capital_divTax_a24 : MyGlobal.Capital.divTax 300000 = (300000 - 100000) * 2 / 100 ∧ MyGlobal.Capital.divTax 100000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_act53_online2026_agc_20261127.txt (sha256 fd880f1835ec5516, offset 907201), in force: Income Tax Act 1967 [Act 53], Online Version of Updated Text of Reprint as at 1 January 2026 (latest amendment Act 875; lom.agc.gov.my, copied by A24 from exchange/law/MY + ARCHIVE_INDEX): Schedule 1 Part I para. 2A: first 150,000 at 15 per cent, next 450,000 at 17 per cent, above 600,000 at 24 per cent (ticks = ringgit x basis points): "2A. Subject to paragraphs 2B, 2C and 3, income tax shall be charged for a year of assessment on the chargeable income of a company resident and incorporated in Malaysia which has a paid-up capital in respect of ordinary shares of two million five hundred thousand ringgit and less at the beginning of the basis period for a year of assessment and gross income from source or sources consisting of a b". Reviewed. -/
theorem anchor_MyGlobal_Corporate_citSme_a24 : MyGlobal.Corporate.citSme.sched.ticks 150000 = 225000000 ∧ MyGlobal.Corporate.citSme.sched.ticks 600000 = 990000000 ∧ MyGlobal.Corporate.citSme.sched.ticks 1000000 = 1950000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_act53_online2026_agc_20261127.txt (sha256 fd880f1835ec5516, offset 911628), in force: Income Tax Act 1967 [Act 53], Online Version of Updated Text of Reprint as at 1 January 2026 (latest amendment Act 875; lom.agc.gov.my, copied by A24 from exchange/law/MY + ARCHIVE_INDEX): Schedule 1 Part II items 1-2: non-resident interest 15 % and royalty 10 % of gross; Part V: s. 4A services 10 % of gross (the s. 108 dividend row is not compared): "PART II Notwithstanding Part I, income tax shall be charged on the following income at the following rates– Type of income Rate of income tax 1. Income of a non-resident person consisting of interest (other than interest on an approved loan or interest of the kind referred to in paragraph 33 of Part I, Schedule 6) derived from Malaysia … 15% of gross 2. Income of a non-resident person consisting o". Reviewed. -/
theorem anchor_MyGlobal_Corporate_wht_a24 : (MyGlobal.Corporate.wht.rules.take 3).map (·.rateBp) = [1500, 1000, 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stampact1949_sch1_gl_20261212.md (sha256 61dfddc36c1f72d4, offset 12255), in force: Stamp Act 1949 [Act 378] First Schedule item 32 (ab) as inserted by Finance Act 2025 (Act 875), in force 1 January 2026: "(ab) On sale of any residential property from RM8.00 for every RM100.00". Reviewed. -/
theorem anchor_O3_MyY26_dutyForeign : MyGlobal.Y2026.Property.dutyForeign.sched = TaxKernel.Schedule.flat 800 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_service_tax_rate_amendment_order_2025_pua173_wb20260122.txt (sha256 a76fb93f10c8218c, offset 1324), in force: Perintah Cukai Perkhidmatan (Kadar Cukai) (Pindaan) 2025, P.U. (A) 173/2025 para. 3 (8 %; First Schedule 6 %), in force 1 July 2025, unchanged in 2026: "3. (1) Kadar cukai perkhidmatan yang hendak dikenakan dan dilevikan atas semua perkhidmatan ditetapkan pada lapan peratus daripada harga, nilai, premium atau sumbangan takaful bagi perkhidmatan bercukai yang ditentukan mengikut seksyen 9 Akta. 2 P.U. (A) 173 (2) Walau apa pun subperenggan (1), kadar cukai perkhidmatan yang hendak dikenakan dan dilevikan atas perkhidmatan bercukai yang dinyatakan— ". Reviewed. -/
theorem anchor_O3_MyVat : MyGlobal.Consumption.vat.standard = 800 ∧ MyGlobal.Consumption.vat.reduced = 600 := ⟨rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_epf1991_act452_online2026_agc.txt (sha256 eb753917c471464a, offset 155309), in force: Employees Provident Fund Act 1991 [Act 452] Third Schedule, AGC Online 2026 text as at 1 October 2025; in force 2026 Part A employer 640 (x12 = 7,680) and row 5,100.01-5,200.00 employer 624 (x12 = 7,488): "From 4,900.01 to 4,920.00 640.00 542.00 1,182.00". Reviewed. -/
theorem anchor_O3_MyEmployerEpf : MyGlobal.Social.employerEpfAnnual 58920 = 7680 ∧ MyGlobal.Social.employerEpfAnnual 61800 = 7488 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_epf1991_act452_online2026_agc.txt (sha256 eb753917c471464a, offset 210233), in force: Employees Provident Fund Act 1991 [Act 452] Third Schedule, AGC Online 2026 text as at 1 October 2025; in force 2026 Part E (age 60+): employer 800 at 20,000 (x12 = 9,600): "From 19,900.01 to 20,000.00 800.00 0.00 800.00 and for the months where the wages exceed RM20,000.00, the contribution by the employee shall be calculated at the rate of 0.0% of the amount of wages for the month, and the contribution by the employer shall be calculated at the rate of 4% of the amount of wages for the month". Reviewed. -/
theorem anchor_O3_MyEmployerEpfE : MyGlobal.Social.employerEpfPartEAnnual 240000 = 9600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_socso1969_act4_online2026_agc.txt (sha256 9a6f34200ae130e2, offset 152010), in force: Employees' Social Security Act 1969 [Act 4] Third Schedule para. 2 Part I (as amended by Act A1724), AGC Online 2026 text as at 1 October 2024; in force 2026 employer share (item 11 RM11.35; item 65 RM104.15): "exceed RM600 but not RM700 … RM11.35 RM3.25 RM14.60". Reviewed. -/
theorem anchor_O3_MySocsoEmployer : MyGlobal.Social.socsoMonthlySen 30 1 = 40 ∧ MyGlobal.Social.socsoMonthlySen 650 1 = 1135 ∧ MyGlobal.Social.socsoMonthlySen 5950 1 = 10415 ∧ MyGlobal.Social.socsoMonthlySen 9000 1 = 10415 ∧ MyGlobal.Social.socsoMonthlySen 9000 2 = 7440 := by decide
