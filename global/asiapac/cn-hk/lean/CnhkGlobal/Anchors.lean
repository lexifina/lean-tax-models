import CnhkGlobal.Corporate
import CnhkGlobal.Salaries
import CnhkGlobal.Y2026.PitLine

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
