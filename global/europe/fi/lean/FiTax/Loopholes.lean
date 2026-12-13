import FiTax.Tests
import TaxKernel.WellFormed

/-!
# Finland 2025: the findings as theorems (FINDINGS.md F-numbers), checked by `decide` (cents, Helsinki 5,30 %,
age 40 unless stated, no church tax)
-/

namespace FiTax
open TaxKernel

/-- Everything one person pays (state + capital + YLE + municipal + church tax, contributions), no spouse. -/
def personTotal (r : Rates) (p : Person) : Int :=
  let x := finishAlone (stage r p) p 0
  x.stateTotal + x.st.yle + x.local + x.employee

def helsinki : Rates := {}

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F1: one cent of pay at 16 861,99 € costs 141,64 € of päivärahamaksu; the pay must reach 17 022 € before the
worker is as well off as at 16 861,99 € (a 160 € dead zone).
Inputs anchored in the in-force text (2025): `anchor_FiTax_stateSchedule_2025`, `anchor_FiTax_basicTaper_2025`, `anchor_FiTax_helsinkiRate`, `anchor_FiTax_yle_2025`, `anchor_FiTax_tyel_2025`, `anchor_FiTax_unemploymentRate`, `anchor_FiTax_dailyAllowance_2025`, `anchor_FiTax_medicalRate`, `anchor_FiTax_expenseDeduction`, `anchor_FiTax_workCreditRate`, `anchor_FiTax_workCreditMax_2025`, `anchor_FiTax_workCreditTaper_2025` (2025 texts: asteikkolaki 701/2024, TVL as worded for 2025 (Finlex consolidation, earlier wordings), Yleisradioverolaki 920/2024, Verohallinto's 2025 contribution and municipal-rate tables, Kela 2025; the functions' age limits act on a 40-year-old employee or a pensioner without wages; church tax off). Checked by hand, A19. -/
theorem f1_daily_notch :
    personTotal helsinki { wages := 1686200 } - personTotal helsinki { wages := 1686199 } = 14164 ∧
    1702100 - personTotal helsinki { wages := 1702100 } < 1686199 - personTotal helsinki { wages := 1686199 } ∧
    1702200 - personTotal helsinki { wages := 1702200 } ≥ 1686199 - personTotal helsinki { wages := 1686199 } := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F2: the 2025 work credit is still withdrawn (3,44 %) up to 125 240 € of pay, so 10 000 € more pay at 110 000 €
costs more than at 400 000 € (55,99 % vs 54,85 %: above the top rate).
Inputs anchored in the in-force text (2025): `anchor_FiTax_stateSchedule_2025`, `anchor_FiTax_basicTaper_2025`, `anchor_FiTax_helsinkiRate`, `anchor_FiTax_yle_2025`, `anchor_FiTax_tyel_2025`, `anchor_FiTax_unemploymentRate`, `anchor_FiTax_dailyAllowance_2025`, `anchor_FiTax_medicalRate`, `anchor_FiTax_expenseDeduction`, `anchor_FiTax_workCreditRate`, `anchor_FiTax_workCreditMax_2025`, `anchor_FiTax_workCreditTaper_2025` (2025 texts: asteikkolaki 701/2024, TVL as worded for 2025 (Finlex consolidation, earlier wordings), Yleisradioverolaki 920/2024, Verohallinto's 2025 contribution and municipal-rate tables, Kela 2025; the functions' age limits act on a 40-year-old employee or a pensioner without wages; church tax off). Checked by hand, A19.
2025 law. Under the 2026 text (TVL 125 § 2 mom as amended by 1141/2025: the work credit falls by 2 % only between 35 000 and 50 550 € and then stays at 3 119 € or more) the model's 2026 path (FiTax26.stageY yp2026) gives the same 4 898,83 € on 110 000-120 000 € as on 400 000-410 000 € (A3 evaluation 2026-12-11): the finding does not hold in 2026. -/
theorem f2_hump :
    personTotal helsinki { wages := 12000000 } - personTotal helsinki { wages := 11000000 }
      > personTotal helsinki { wages := 41000000 } - personTotal helsinki { wages := 40000000 } := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F3: because the tax is not convex there, bunching pays: 155 000 € + 97 000 € over two years costs 950,36 € less
than 126 000 € in each.
Inputs anchored in the in-force text (2025): `anchor_FiTax_stateSchedule_2025`, `anchor_FiTax_basicTaper_2025`, `anchor_FiTax_helsinkiRate`, `anchor_FiTax_yle_2025`, `anchor_FiTax_tyel_2025`, `anchor_FiTax_unemploymentRate`, `anchor_FiTax_dailyAllowance_2025`, `anchor_FiTax_medicalRate`, `anchor_FiTax_expenseDeduction`, `anchor_FiTax_workCreditRate`, `anchor_FiTax_workCreditMax_2025`, `anchor_FiTax_workCreditTaper_2025` (2025 texts: asteikkolaki 701/2024, TVL as worded for 2025 (Finlex consolidation, earlier wordings), Yleisradioverolaki 920/2024, Verohallinto's 2025 contribution and municipal-rate tables, Kela 2025; the functions' age limits act on a 40-year-old employee or a pensioner without wages; church tax off). Checked by hand, A19.
2025 law. Under the 2026 text (TVL 125 § 2 mom as amended by 1141/2025: the work credit falls by 2 % only between 35 000 and 50 550 € and then stays at 3 119 € or more) the 2026 path gives 0,02 € (rounding only) (A3 evaluation 2026-12-11): the finding does not hold in 2026. -/
theorem f3_bunching :
    2 * personTotal helsinki { wages := 12600000 }
      - (personTotal helsinki { wages := 15500000 } + personTotal helsinki { wages := 9700000 }) = 95036 := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F4: an owner with no salary and no net assets takes 20 000 € of dividend: 15 000 € is earned income (TVL 33 b §
2 mom) covered by the perusvähennys and the work credit, no contributions: 0 € of personal tax. With net assets of
250 000 € or more the same dividend is 5 000 € of capital income: 1 500 €.
Inputs anchored in the in-force text (2025): `anchor_FiTax_stateSchedule_2025`, `anchor_FiTax_basicTaper_2025`, `anchor_FiTax_helsinkiRate`, `anchor_FiTax_yle_2025`, `anchor_FiTax_tyel_2025`, `anchor_FiTax_unemploymentRate`, `anchor_FiTax_dailyAllowance_2025`, `anchor_FiTax_medicalRate`, `anchor_FiTax_expenseDeduction`, `anchor_FiTax_workCreditRate`, `anchor_FiTax_workCreditMax_2025`, `anchor_FiTax_workCreditTaper_2025`, `anchor_FiTax_capitalSchedule_2025` (the 15 000 € earned share and 5 000 € capital share are the statement's inputs, = `anchor_FiTax_unlisted_33b1`, `anchor_FiTax_unlisted_33b2`) (2025 texts: asteikkolaki 701/2024, TVL as worded for 2025 (Finlex consolidation, earlier wordings), Yleisradioverolaki 920/2024, Verohallinto's 2025 contribution and municipal-rate tables, Kela 2025; the functions' age limits act on a 40-year-old employee or a pensioner without wages; church tax off). Checked by hand, A19. -/
theorem f4_owner_zero_assets :
    personTotal helsinki { earnedDiv := 1500000 } = 0 ∧ personTotal helsinki { capital := 500000 } = 150000 := by
  decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text: `anchor_FiTax_unlisted_33b1`, `anchor_FiTax_unlisted_33b2`. -/
theorem f4_split_zero : unlistedSplit 2000000 0 = (0, 1500000) := by decide
/-- Inputs anchored in the in-force text: `anchor_FiTax_unlisted_33b1`, `anchor_FiTax_unlisted_33b2`. -/
theorem f4_split_250k : unlistedSplit 2000000 25000000 = (500000, 0) := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F5: 60 000 € of capital gains in one year cost 1 040 € more than 30 000 € in each of two (30/34 %).
Inputs anchored in the in-force text (2025): `anchor_FiTax_capitalSchedule_2025`, `anchor_FiTax_yle_2025` (2025 texts: asteikkolaki 701/2024, TVL as worded for 2025 (Finlex consolidation, earlier wordings), Yleisradioverolaki 920/2024, Verohallinto's 2025 contribution and municipal-rate tables, Kela 2025; the functions' age limits act on a 40-year-old employee or a pensioner without wages; church tax off). Checked by hand, A19. -/
theorem f5_capital_timing :
    personTotal helsinki { capital := 6000000 } - 2 * personTotal helsinki { capital := 3000000 } = 104000 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F6: the same 25 000 € taxed as pension (age 70) or as pay (age 40): the pensioner pays 750,23 € more.
Inputs anchored in the in-force text (2025): `anchor_FiTax_stateSchedule_2025`, `anchor_FiTax_basicTaper_2025`, `anchor_FiTax_helsinkiRate`, `anchor_FiTax_yle_2025`, `anchor_FiTax_tyel_2025`, `anchor_FiTax_unemploymentRate`, `anchor_FiTax_dailyAllowance_2025`, `anchor_FiTax_medicalRate`, `anchor_FiTax_expenseDeduction`, `anchor_FiTax_workCreditRate`, `anchor_FiTax_workCreditMax_2025`, `anchor_FiTax_workCreditTaper_2025`, `anchor_FiTax_pensionDeduction_2025`, `anchor_FiTax_nationalPension_2025`, `anchor_FiTax_medicalExtra_2025`, `anchor_FiTax_pensionSurtaxRate`, `anchor_FiTax_pensionSurtaxThreshold` (2025 texts: asteikkolaki 701/2024, TVL as worded for 2025 (Finlex consolidation, earlier wordings), Yleisradioverolaki 920/2024, Verohallinto's 2025 contribution and municipal-rate tables, Kela 2025; the functions' age limits act on a 40-year-old employee or a pensioner without wages; church tax off). Checked by hand, A19. -/
theorem f6_pension_vs_pay :
    personTotal helsinki { age := 70, pension := 2500000 } - personTotal helsinki { wages := 2500000 } = 75023 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F7: a single parent of two (5 and 9) who marries loses the child-benefit supplement (1 759,20 €/year) and half of
the doubled work-credit increase (100 €).
Inputs anchored in the in-force text: `anchor_FiTax_childBenefit_7_2025`, `anchor_FiTax_childBenefitUnder3_2025`, `anchor_FiTax_childBenefitAgeLimit` (Lapsilisälaki 1 § and 7 § as amended by 1299/2023, in force throughout 2025; `childBenefitMonth` reads only `childBenefitBase`, `childBenefitUnder3`, `childBenefitSingle`, `childBenefitAgeLimit`). Checked by hand, A17. -/
theorem f7_marriage_cb : 12 * (childBenefitMonth [9, 5] true - childBenefitMonth [9, 5] false) = 175920 := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text: `anchor_FiTax_workCreditAge65`, `anchor_FiTax_workCreditChild_2025`, `anchor_FiTax_workCreditMax_2025`
(TVL 125 § 2 and 4 mom as in force in 2025, the FiTax year; `workCreditMaxOf` reads only these three). -/
theorem f7_marriage_wc :
    workCreditMaxOf { wages := 3000000, kids := 2, sole := true } - workCreditMaxOf { wages := 3000000, kids := 2 } = 10000 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F8: a 2 000 € capital deficit of a low earner (12 000 € pay) gives a 600 € credit that no tax can absorb this
year (it becomes a capital loss to carry forward, TVL 60 § 2 mom); a spouse could have used it (134 §).
Inputs anchored in the in-force text (2025): `anchor_FiTax_stateSchedule_2025`, `anchor_FiTax_basicTaper_2025`, `anchor_FiTax_helsinkiRate`, `anchor_FiTax_yle_2025`, `anchor_FiTax_tyel_2025`, `anchor_FiTax_unemploymentRate`, `anchor_FiTax_dailyAllowance_2025`, `anchor_FiTax_medicalRate`, `anchor_FiTax_expenseDeduction`, `anchor_FiTax_workCreditRate`, `anchor_FiTax_workCreditMax_2025`, `anchor_FiTax_workCreditTaper_2025`, `anchor_FiTax_capitalSchedule_2025`, `anchor_FiTax_deficitRate`, `anchor_FiTax_deficitMax` (2025 texts: asteikkolaki 701/2024, TVL as worded for 2025 (Finlex consolidation, earlier wordings), Yleisradioverolaki 920/2024, Verohallinto's 2025 contribution and municipal-rate tables, Kela 2025; the functions' age limits act on a 40-year-old employee or a pensioner without wages; church tax off). Checked by hand, A19. -/
theorem f8_deficit_lost :
    (finishAlone (stage helsinki { wages := 1200000, capital := -200000 }) { wages := 1200000, capital := -200000 } 0).deficitLost
      = 60000 := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- G1 (HE 98/2025, 2025 law): "Kun puhdas ansiotulo ylittää noin 125 300 euroa, työtulovähennystä ei enää myönnetä."
The credit already ends at a puhdas ansiotulo of 124 490 €: at 124 500 € it is 0 (125 240 € is the *pay*).
Inputs anchored in the in-force text (2025): `anchor_FiTax_expenseDeduction`, `anchor_FiTax_workCreditRate`, `anchor_FiTax_workCreditMax_2025`, `anchor_FiTax_workCreditTaper_2025`, `anchor_FiTax_workCreditAge65` (2025 texts: asteikkolaki 701/2024, TVL as worded for 2025 (Finlex consolidation, earlier wordings), Yleisradioverolaki 920/2024, Verohallinto's 2025 contribution and municipal-rate tables, Kela 2025; the functions' age limits act on a 40-year-old employee or a pensioner without wages; church tax off). Checked by hand, A19.
2025 law. Under the 2026 text (TVL 125 § 2 mom as amended by 1141/2025: the work credit falls by 2 % only between 35 000 and 50 550 € and then stays at 3 119 € or more) the credit no longer ends: the 2026 path gives 3 119 € at 125 250 € of pay (A3 evaluation 2026-12-11): the finding does not hold in 2026. -/
theorem g1_he98_threshold :
    netEarned { wages := 12525000 } = 12450000 ∧ workCredit { wages := 12525000 } = 0 ∧
    0 < workCredit { wages := 12523000 } := by decide

/-- G2 (HE 108/2024, 2024 law): "Ansiotulovähennystä ei myönnetä osittaisenakaan, jos ... puhtaan ansiotulon määrä
ylittää noin 94 084 euroa." TVL 105 a § (1123/2022): max 3 570 €, "pienenee 4,5 prosentilla puhtaan ansiotulon
14 000 euroa ylittävältä osalta": it ends at 93 333,33 € of puhdas ansiotulo (94 083,33 € is the pay). -/
def earnedIncomeDeduction2024 : Taper := { full := eur 3570, start := eur 14000, num := 45, den := 1000 }

-- provenance: property (well-formedness of the parameter record)
/-- Inputs anchored in the in-force text: `anchor_FiTax_earnedIncomeDeduction2024` (TVL 105 a § as in force in 2024). -/
theorem earnedIncomeDeduction2024_valid : TaxKernel.Taper.wf earnedIncomeDeduction2024 = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text: `anchor_FiTax_earnedIncomeDeduction2024` (TVL 105 a § as in force in 2024, the year G2 is
about; repealed by 702/2024 from 1.1.2025). -/
theorem g2_he108_threshold :
    earnedIncomeDeduction2024.amount 9333334 = 0 ∧ 0 < earnedIncomeDeduction2024.amount 9333300 ∧
    earnedIncomeDeduction2024.amount 9408400 = 0 := by decide

end FiTax
