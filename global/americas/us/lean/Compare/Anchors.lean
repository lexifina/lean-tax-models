import Compare.Extra
import Compare.Us

/-!
# Compare: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/irs_notice_2025-67_20261211.txt (sha256 47c7f01833b88b99, offset 1253), in force: IRS Notice 2025-67 (limits for 2026): §415(c)(1)(A), §402(g)(1), §414(v)(2)(B)(i), §414(v)(2)(E)(i): "bution plans under section 415(c)(1)(A) is increased in 2026 from $70,000 to $72,000. The Code provides that various other amounts are to be adjusted at the same time and in the same manner as the limitation of section 415(b)(1)(A). After taking into account the applicable rounding rules, the amounts for 2026 are as follows: The limitation under section 402(g)(1) on the exclusion for elective defe". Reviewed. -/
theorem anchor_Compare_Extra_yp : (Compare.Extra.yp 2026).annualAdditions = 72000 ∧ (Compare.Extra.yp 2026).deferral = 24500 ∧ (Compare.Extra.yp 2026).catchUp = 8000 ∧ (Compare.Extra.yp 2026).catchUp6063 = 11250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/irs_notice_2025-67_20261211.txt (sha256 47c7f01833b88b99, offset 8615), in force: IRS Notice 2025-67 (limits for 2026): §219(b)(5)(A), (B): ")(5)(A), which limits the amount of an individual’s deductible qualified retirement contributions for a taxable year is increased from $7,000 to $7,500. The deductible amount pursuant to section 219(b)(5)(B)(ii) for individuals who have attained age 50 before the close of the taxable year is increased from $1,000 to $1,1". Reviewed. -/
theorem anchor_Compare_Extra_yp_ira : (Compare.Extra.yp 2026).iraLimit = 7500 ∧ (Compare.Extra.yp 2026).iraCatchUp = 1100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/irs_notice_2025-67_20261211.txt (sha256 47c7f01833b88b99, offset 10628), in force: IRS Notice 2025-67 (limits for 2026): §408A(c)(3)(B)(ii)(I), (II): "couple’s income is between $242,000 and $252,000, increased from between $236,000 and $246,000. For a married individual filing a separate return who is an active participant, the phase-out range is not subject to an annual cost-of-living adjustment and remains $0 to $10,000. The adjusted gross income limitation under section 408A(c)(3)(B)(ii)(I) for determining the maximum Roth IRA contribution f". Reviewed. -/
theorem anchor_Compare_Extra_yp_roth : (Compare.Extra.yp 2026).rothJoint = 242000 ∧ (Compare.Extra.yp 2026).rothSingle = 153000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/irs_rp-25-19_20261211.txt (sha256 664377251918c895, offset 653), in force: IRS Rev. Proc. 2025-19 §3 (calendar year 2026 HSA limits, §223(b)(2)(A), (B)): "calendar year 2026, the annual limitation on deductions under § 223(b)(2)(A) for an individual with self-only coverage under a high -2- deductible health plan is $4,400. For calendar year 2026, the annual limitation on deductions under § 223(b)(2)(B) for an individual with family coverage under a high deductible health plan is $8,750. (2) High deductible health plan. For calendar year 2026, a “hig". Reviewed. -/
theorem anchor_Compare_Extra_yp_hsa : (Compare.Extra.yp 2026).hsaSelf = 4400 ∧ (Compare.Extra.yp 2026).hsaFamily = 8750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fr_2025-01377_hhs_poverty2025_20261211.txt (sha256 10fbfb2abc3f1e07, offset 4926), in force: HHS 2025 poverty guidelines, 90 FR 5917 (FR Doc 2025-01377); used for coverage year 2026 (26 U.S.C. § 36B(d)(3)(B)): "2025 Poverty Guidelines for the 48 Contiguous States and the District of Columbia Persons in family/household Poverty guideline 1 $15,650 2 21,150 3 26,650 4 32,150 5 37,650 6 43,150 7 48,650 8 54,150 For families/households with more than 8 persons, add $5,500 for each a". Reviewed. -/
theorem anchor_Compare_Extra_fpl2025 : Compare.Extra.fpl2025 1 = 15650 ∧ Compare.Extra.fpl2025 4 = 32150 ∧ Compare.Extra.fpl2025 8 = 54150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssa_fr2024-24871_cola2025_20261127.txt (sha256 e5000cace2feed0f, offset 22703), in force: SSA, Cost-of-Living Increase and Other Determinations for 2025, 89 FR 85276 (25.10.2024; govinfo PDF copied by A24 from exchange/law/US + ARCHIVE_INDEX): OASDI contribution and benefit base $176,100 for remuneration paid in 2025 (2025 module): "OASDI Contribution and Benefit Base General The OASDI contribution and benefit base is $176,100 for remuneration paid in 2025". Reviewed. -/
theorem anchor_Compare_Us_wageBase_a24 : Compare.Us.wageBase = 176100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/usc26_223_gl_20261213.md (sha256 c2ec86712079a11f, offset 20565), in force: 26 U.S.C. § 223(f)(4)(A), in force 2026 (US Code release point 119-138): 20 % of the includible distribution; (C) none after the age in SSA § 1811, which is 65 (42 U.S.C. § 1395c, saved). Arithmetic: 20 % x 12,345 = 2,469; at age 65, 0: "shall be increased by 20 percent of the amount which is so includible.". Reviewed. -/
theorem anchor_Compare_Extra_hsaAdditionalTax_o1 : Compare.Extra.hsaAdditionalTax 64 { hsaNonMedicalDistributions := 12345 } = 2469 ∧ Compare.Extra.hsaAdditionalTax 65 { hsaNonMedicalDistributions := 12345 } = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/usc26_280A_gl_20261213.md (sha256 7eeb84aafdebdd50, offset 12940), in force: 26 U.S.C. § 280A(g), in force 2026: rent from a residence rented for less than 15 days is not included. Arithmetic: 14 days gives 0; 15 days gives the full 9,876: "such dwelling unit is actually rented for less than 15 days during the taxable year". Reviewed. -/
theorem anchor_Compare_Extra_residenceRentTaxable_o1 : Compare.Extra.residenceRentTaxable { residenceRentalIncome := 9876, residenceRentalDays := 14 } = 0 ∧ Compare.Extra.residenceRentTaxable { residenceRentalIncome := 9876, residenceRentalDays := 15 } = 9876 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/usc26_613A_gl_20261213.md (sha256 320db1e17c1d7c92, offset 3194), in force: 26 U.S.C. § 613A(c)(1), in force 2026: percentage depletion of 15 % of gross income. Arithmetic: gross 100,000, no costs: 100,000 - 15,000 = 85,000: "and 15 percent shall be deemed to be specified in subsection (b) of section 613". Reviewed. -/
theorem anchor_Compare_Extra_oilGasNet_o1 : Compare.Extra.oilGasNet { oilGasGross := 100000 } = 85000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/usc26_469_gl_20261213.md (sha256 bf822f689c4e24c9, offset 15183), in force: 26 U.S.C. § 469(i)(2), (3)(A), in force 2026: offset of $25,000 at most, reduced by 50 % of AGI above $100,000. Arithmetic: loss 40,000: AGI 100,000 gives 25,000; 130,000 gives 25,000 - 15,000 = 10,000; 150,000 gives 0: "shall be reduced (but not below zero) by 50 percent of the amount by which the adjusted gross income of the taxpayer for the taxable year exceeds $100,000.". Reviewed. -/
theorem anchor_Compare_Extra_rentalAllowedLoss_o1 : Compare.Extra.rentalAllowedLoss { rentalNet := -40000 } false false 100000 = 25000 ∧ Compare.Extra.rentalAllowedLoss { rentalNet := -40000 } false false 130000 = 10000 ∧ Compare.Extra.rentalAllowedLoss { rentalNet := -40000 } false false 150000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/usc26_163_olrc_20261211.txt (sha256 78498b255a234c47, offset 22007), in force: 26 U.S.C. § 163(h)(3)(B)(ii), (F)(i)(II), (F)(iii), permanent from 2026 (Pub. L. 119-21 § 70108): $750,000 ($375,000 MFS); pre-2018 debt $1,000,000 ($500,000). Arithmetic: interest 30,000 on 1,500,000 of debt: post-2017 30,000 x 750/1,500 = 15,000, MFS 7,500; pre-2018 30,000 x 1,000/1,500 = 20,000, MFS 10,000: "Subparagraph (B)(ii) shall be applied by substituting “$750,000 ($375,000” for “$1,000,000 ($500,000”.". Reviewed. -/
theorem anchor_Compare_Extra_qualifiedResidenceInterest_o1 : Compare.Extra.qualifiedResidenceInterest { mortgageInterest := 30000, mortgageDebt := 1500000 } false = 15000 ∧ Compare.Extra.qualifiedResidenceInterest { mortgageInterest := 30000, mortgageDebt := 1500000 } true = 7500 ∧ Compare.Extra.qualifiedResidenceInterest { mortgageInterest := 30000, mortgageDebtPre2018 := 1500000 } false = 20000 ∧ Compare.Extra.qualifiedResidenceInterest { mortgageInterest := 30000, mortgageDebtPre2018 := 1500000 } true = 10000 := by decide
