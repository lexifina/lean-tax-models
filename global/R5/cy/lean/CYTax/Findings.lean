import CYTax.Basic

/-! # Cyprus 2025: the findings of FINDINGS.md as statements about the model (cents; concrete households,
`decide +kernel`: checked by Lean's kernel, no compiler in the trusted base). Names match the `Lean:` lines in FINDINGS.md. -/

namespace CYTax
open TaxKernel

/-- 2026 tax on taxable income (Second Schedule 1(γ)), for the timing findings. -/
def scaleTax26 (ti : Int) : Int := divR .halfUp (scale2026.ticks ti) 10000

/-! ## F2: ITL art. 8(23Α): one cent of pay above €55.000 exempts half the pay -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- At 55.000,00 € the newcomer pays 7.495,75 € income tax; at 55.000,01 € he pays 500,00 €.
Inputs anchored in the in-force text (2025): `anchor_CYTax_ex23ARate`, `anchor_CYTax_ex23AThreshold`, `anchor_CYTax_siEmployeeRate`, `anchor_CYTax_siCeiling_2025`, `anchor_CYTax_gesyEmployee`, `anchor_CYTax_gesyCap`, `anchor_CYTax_art14Cap_one_fifth`, `anchor_CYTax_scale2025` (the other parameters `person` reads, art. 8(21Α), self-employed SI, GESY on pensions and income, the rent deduction and SDC, are anchored too and act on zero amounts here). Checked by hand, A19. -/
theorem notch23A :
    (person {} {w := 5500000, ex := "23A"}).tax = 749575 ∧
    (person {} {w := 5500001, ex := "23A"}).tax = 50000 := by decide +kernel

/-! ## F3: the art. 14 one-fifth cap bites on the 23Α newcomer (contributions on exempt pay lost) -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- At 55.000,01 € under 23Α: SI + GESY = 6.297,50 € but only 5.500,00 € (one fifth of 27.500,01 €) is
deductible.
Inputs anchored in the in-force text (2025): `anchor_CYTax_ex23ARate`, `anchor_CYTax_ex23AThreshold`, `anchor_CYTax_siEmployeeRate`, `anchor_CYTax_siCeiling_2025`, `anchor_CYTax_gesyEmployee`, `anchor_CYTax_gesyCap`, `anchor_CYTax_art14Cap_one_fifth`, `anchor_CYTax_scale2025` (the other parameters `person` reads, art. 8(21Α), self-employed SI, GESY on pensions and income, the rent deduction and SDC, are anchored too and act on zero amounts here). Checked by hand, A19. -/
theorem cap23A_bites :
    let r := person {} {w := 5500001, ex := "23A"}
    r.art14Claim = 629750 ∧ r.art14Cap = 550000 ∧ r.art14 = 550000 := by decide +kernel

/-! ## F4: child benefit and single-parent benefit cliffs (CBL Schedule para 2, 4, 8) -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Rests on model parameters `cbTable2025`, checked against secondary source: European Commission JRC, EUROMOD Country Report Cyprus 2022-2025, 2026 (Table 2.6 / 2.7, 2025 amounts; law/secondary/euromod-jrc-cr-cy-2022-2025-20261213.pdf, sha256 d4f6f78b; official texts refused: gov.cy 403, cylaw.org 403, mof.gov.cy 404; not anchored); anchored: `anchor_CYTax_cbCol1`, `anchor_CYTax_cbCol2`, `anchor_CYTax_cbCol3`, `anchor_CYTax_cbLimit_2025`. (The 2025 amounts are the 98(I)/2024 Table A/B amounts indexed under Schedule para 7 by the average ATA rise; no text in the record prints the factor or the indexed amounts: EUROMOD source.) -/
theorem cb_cliff_one_child : childBenefit 1 4900000 = 47879 ∧ childBenefit 1 4900001 = 0 := by decide +kernel
/-- Rests on model parameters `cbTable2025`, checked against secondary source: European Commission JRC, EUROMOD Country Report Cyprus 2022-2025, 2026 (Table 2.6 / 2.7, 2025 amounts; law/secondary/euromod-jrc-cr-cy-2022-2025-20261213.pdf, sha256 d4f6f78b; official texts refused: gov.cy 403, cylaw.org 403, mof.gov.cy 404; not anchored); anchored: `anchor_CYTax_cbCol1`, `anchor_CYTax_cbCol2`, `anchor_CYTax_cbCol3`, `anchor_CYTax_cbLimit_2025`. (The 2025 amounts are the 98(I)/2024 Table A/B amounts indexed under Schedule para 7 by the average ATA rise; no text in the record prints the factor or the indexed amounts: EUROMOD source.) -/
theorem cb_cliff_two_children : childBenefit 2 5900000 = 86996 ∧ childBenefit 2 5900001 = 0 := by decide +kernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Rests on model parameters `cbTable2025`, checked against secondary source: European Commission JRC, EUROMOD Country Report Cyprus 2022-2025, 2026 (Table 2.6 / 2.7, 2025 amounts; law/secondary/euromod-jrc-cr-cy-2022-2025-20261213.pdf, sha256 d4f6f78b; official texts refused: gov.cy 403, cylaw.org 403, mof.gov.cy 404; not anchored); anchored: `anchor_CYTax_cbCol1`, `anchor_CYTax_cbCol2`, `anchor_CYTax_cbCol3`, `anchor_CYTax_cbLimit_2025`. (The 2025 amounts are the 98(I)/2024 Table A/B amounts indexed under Schedule para 7 by the average ATA rise; no text in the record prints the factor or the indexed amounts: EUROMOD source.) -/
theorem cb_cliff_three_children : childBenefit 3 6400000 = 260991 ∧ childBenefit 3 6400001 = 0 := by decide +kernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Rests on model parameters `cbTable2025`, checked against secondary source: European Commission JRC, EUROMOD Country Report Cyprus 2022-2025, 2026 (Table 2.6 / 2.7, 2025 amounts; law/secondary/euromod-jrc-cr-cy-2022-2025-20261213.pdf, sha256 d4f6f78b; official texts refused: gov.cy 403, cylaw.org 403, mof.gov.cy 404; not anchored); anchored: `anchor_CYTax_cbCol1`, `anchor_CYTax_cbCol2`, `anchor_CYTax_cbCol3`, `anchor_CYTax_cbLimit_2025`. (The 2025 amounts are the 98(I)/2024 Table A/B amounts indexed under Schedule para 7 by the average ATA rise; no text in the record prints the factor or the indexed amounts: EUROMOD source.) -/
theorem cb_cliff_four_children : childBenefit 4 6900000 = 572100 ∧ childBenefit 4 6900001 = 0 := by decide +kernel
/-- Lone parent, one child: 2.310,36 € single-parent benefit + 478,79 € child benefit lost at 49.000,01 €.
Rests on model parameters `cbTable2025`, `spMonthly2025High`, `spMonthly2025Low`, checked against secondary source: European Commission JRC, EUROMOD Country Report Cyprus 2022-2025, 2026 (Table 2.6 / 2.7, 2025 amounts; law/secondary/euromod-jrc-cr-cy-2022-2025-20261213.pdf, sha256 d4f6f78b; official texts refused: gov.cy 403, cylaw.org 403, mof.gov.cy 404; not anchored); anchored: `anchor_CYTax_cbCol1`, `anchor_CYTax_cbCol2`, `anchor_CYTax_cbCol3`, `anchor_CYTax_cbLimit_2025`, `anchor_CYTax_spLimitLow`, `anchor_CYTax_spLimitHigh`. (The 2025 amounts are the 98(I)/2024 Table A/B amounts indexed under Schedule para 7 by the average ATA rise; no text in the record prints the factor or the indexed amounts: EUROMOD source.) -/
theorem sp_cliff_one_child :
    singleParent true 1 4900000 + childBenefit 1 4900000 = 278915 ∧
    singleParent true 1 4900001 + childBenefit 1 4900001 = 0 := by decide +kernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Five or more children: at 100 000 000 € of family income the benefit is still 5 × 1 430,25 € (CBL Schedule para 2
proviso: no income limit for five or more children; checked at that income only).
Rests on model parameters `cbTable2025`, checked against secondary source: European Commission JRC, EUROMOD Country Report Cyprus 2022-2025, 2026 (Table 2.6 / 2.7, 2025 amounts; law/secondary/euromod-jrc-cr-cy-2022-2025-20261213.pdf, sha256 d4f6f78b; official texts refused: gov.cy 403, cylaw.org 403, mof.gov.cy 404; not anchored); anchored: `anchor_CYTax_cbCol1`, `anchor_CYTax_cbCol2`, `anchor_CYTax_cbCol3`, `anchor_CYTax_cbLimit_2025`. (The 2025 amounts are the 98(I)/2024 Table A/B amounts indexed under Schedule para 7 by the average ATA rise; no text in the record prints the factor or the indexed amounts: EUROMOD source.) -/
theorem cb_five_no_limit : childBenefit 5 100000000 = 5 * 143025 := by decide +kernel

/-! ## F4 inputs vs secondary source (F1, 2026-12-13) -/
-- provenance: independent (secondary: European Commission JRC, EUROMOD Country Report Cyprus 2022-2025, 2026, Table 2.6 annual per child 2025, Table 2.7 monthly 2025)
#guard cbTable2025 = [[59900, 53584, 47879, 0], [71818, 65502, 47879, 43498], [131718, 125402, 95758, 86997], [211177, 192229, 158815, 143025]]
-- provenance: independent (secondary: EUROMOD CR CY 2022-2025, Table 2.7: 215.96 up to 39,000; 192.53 from 39,000 to 49,000)
#guard spMonthly2025Low = 21596 ∧ spMonthly2025High = 19253

/-! ## F5: SDC interest: the €12.000 total-income test is a notch (art. 3(2)(β)(iii)) -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text (2025): `anchor_CYTax_sdcInterest`, `anchor_CYTax_sdcInterestLow`, `anchor_CYTax_sdcInterestLowLimit` (dividend and rent rates, also anchored, act on zero amounts). Checked by hand, A19. -/
theorem sdc_interest_notch :
    (sdc {} {i := 1200000}).2.1 = 36000 ∧ (sdc {} {i := 1200001}).2.1 = 204000 := by decide +kernel

/-! ## F1: social insurance rate printed in SIL art. 5(1)(στ) (8,9 %) vs applied (8,8 %) -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text (2025): `anchor_CYTax_siCeiling_2025`, `anchor_CYTax_siEmployeeRate`, `anchor_CYTax_siEmployeeRateStatute` (8,9 % printed by SIL art. 5(1)(στ); 8,8 % applied per the Social Insurance Services announcement of 27.11.2023; F1 still holds). Checked by hand, A19. -/
theorem si_statute_vs_applied :
    siEmployee {statuteSI := true} siCeiling = 592847 ∧ siEmployee {} siCeiling = 586186 := by decide +kernel

/-! ## F6: owner-manager, non-domiciled: no SDC at all on dividends, interest or rent (SDC Law art. 2) -/
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Inputs anchored in the in-force text (2025): `anchor_CYTax_sdcDividend`, `anchor_CYTax_sdcInterest`, `anchor_CYTax_sdcInterestLow`, `anchor_CYTax_sdcInterestLowLimit`, `anchor_CYTax_sdcRent`, `anchor_CYTax_sdcRentBase` (the statement holds for any rates: the non-domiciled branch returns zero). Checked by hand, A19. -/
theorem nondom_no_sdc (x : Person) : sdc {nonDom := true} x = (0, 0, 0) := by
  simp [sdc]

/-! ## F7: individual taxation: moving rent to a spouse with no income -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- 20.000 € of rent costs a 60.000 € earner 5.071 € of income tax; the same rent in a non-earning spouse's name
costs 0 € (80 % of it, 16.000 €, is inside the 0 % band).
Inputs anchored in the in-force text (2025): `anchor_CYTax_rentDeduction`, `anchor_CYTax_gesyEmployee`, `anchor_CYTax_gesyIncome`, `anchor_CYTax_gesyCap`, `anchor_CYTax_siEmployeeRate`, `anchor_CYTax_siCeiling_2025`, `anchor_CYTax_art14Cap_one_fifth`, `anchor_CYTax_scale2025` (SDC on the rent is a separate levy, also anchored: `anchor_CYTax_sdcRent`, `anchor_CYTax_sdcRentBase`). Checked by hand, A19. -/
theorem rent_to_spouse :
    (person {} {w := 6000000, r := 2000000}).tax - (person {} {w := 6000000}).tax = 507100 ∧
    (person {} {r := 2000000}).tax = 0 := by decide +kernel

/-! ## F8: the 2026 scale as a timing lever -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- A 12.000 € bonus on top of 60.000 €: 4.200 € tax in 2025, 3.600 € in 2026.
Inputs anchored in the in-force text: `anchor_CYTax_scale2025` (2025 scale), `anchor_CYTax_scale2026` (244(I)/2025 art. 24, from 1.1.2026). Checked by hand, A19. -/
theorem bonus_deferral_gain :
    scaleTax 7200000 - scaleTax 6000000 = 420000 ∧ scaleTax26 7200000 - scaleTax26 6000000 = 360000 := by
  decide +kernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- At 72.000 € of taxable income or more, the same income costs 1.585 € less in 2026.
Inputs anchored in the in-force text: `anchor_CYTax_scale2025` (2025 scale), `anchor_CYTax_scale2026` (244(I)/2025 art. 24, from 1.1.2026). Checked by hand, A19. -/
theorem scale_2025_minus_2026_top : scaleTax 7200000 - scaleTax26 7200000 = 158500 := by decide +kernel

/-! ## F9: EUROMOD's "maximum deduction of 3,060" is the 2019 first-phase GESY rate (1,70 %) -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text (2025): `anchor_CYTax_gesyCap`, `anchor_CYTax_gesyIncome` (the statement's 1,70 % is EUROMOD's 2019 first-phase rate, the statement's own figure, unchecked). Checked by hand, A19. -/
theorem gesy_max_deduction : mulBp gesyCap gesyIncome = 477000 ∧ mulBp gesyCap 170 = 306000 := by decide +kernel

/-! ## F10: the reform's six-year sunset on the 17 % SDC for pre-2026 profits -/
/-- SDC Law art. 3(1)(α) as replaced by 245(I)/2025 (from 1.1.2026): "σε ποσοστό πέντε τοις εκατό (5%)", except
proviso (ii): dividends "μέχρι και έξι (6) έτη από την ημερομηνία έναρξης της ισχύος" of that law and "από κέρδη
των φορολογικών ετών μέχρι και το φορολογικό έτος 2025" pay 17 %. -/
def sdcDividend2026 : Int := 500
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- 10.000 € of 2025 after-tax profit: paid out by 2031, 1.700 € SDC; retained, 70 % is deemed distributed at
31.12.2027 (art. 3Γ, 17 %) and the other 30 % paid after 31.12.2031 at 5 %: 1.340 € (−21 %).
Inputs anchored in the in-force text: `anchor_CYTax_sdcDividend`, `anchor_CYTax_sdcDividend2026` (17 % in the 2025 text; the same 17 % is proviso (ii) of the 2026 text for profits up to 2025; 5 % from 1.1.2026 by 245(I)/2025; the 70 % / 30 % split is the statement's own input). Checked by hand, A19. -/
theorem sunset_saving :
    mulBp 1000000 sdcDividend = 170000 ∧
    mulBp 700000 sdcDividend + mulBp 300000 sdcDividend2026 = 134000 := by decide +kernel

end CYTax
