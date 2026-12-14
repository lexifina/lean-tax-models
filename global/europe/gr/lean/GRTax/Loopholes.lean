import GRTax.Theorems

/-! # Findings proved on concrete households (FINDINGS.md F1-F8). Money in cents. -/

namespace GRTax
open TaxKernel

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- F1 (hidden top rate): above 40,000 € of taxable wages the 44 % band and the art. 16 withdrawal (2 %) stack,
so one more euro costs 46 % until the reduction is gone (50,850 € for a taxpayer without children; 68,000 € with
two children, 91,000 € with four). Proved for every income in the band, without children.
2025 law. Under the 2026 scale (ΚΦΕ art. 15 par. 1 as replaced by ν. 5246/2025 art. 3: 39 % from 40 000 to 60 000 €, 44 % above 60 000 €) the model's 2026 path (GRTax26.scaleFor 2026, creditTaper 2026) gives 41 % at 45 000 € without children: the 46 % band of this statement does not exist in 2026; with two or more children 46 % remains between 60 000 € and the end of the art. 16 withdrawal (68 000, 79 000, 91 000 €). A3 evaluation 2026-12-11. -/
theorem hidden_46_band {x : Int} (h1 : eur 40000 ≤ x) (h2 : x + 100 < eur 50850) :
    (scale2020.ticks (x + 100) - BP * (creditTaper 2025 0).amount (x + 100))
      - (scale2020.ticks x - BP * (creditTaper 2025 0).amount x) = 4600 * 100 := by
  have hc : scale2020.ticks (x + (100 : Nat)) - scale2020.ticks x = 4400 * (100 : Nat) := by
    apply Schedule.ticks_const_rate
    intro i hi1 hi2
    simp only [eur] at h1 h2
    simp only [Schedule.rate, scale2020, eur, Schedule.ofList, bandsRate, List.map]
    repeat (first | split | omega)
  have hs : taper0.start ≤ x := by simp only [taper0, eur] at h1 ⊢; omega
  have hin : taper0.floor < taper0.amount (x + taper0.den) := by
    simp only [taper0, Taper.amount, Taper.reduction, divR, pos, eur] at h1 h2 ⊢; omega
  have ha : taper0.amount (x + 100) = taper0.amount x - 2 := Taper.amount_step taper0 taper0_wf hs hin
  rw [taper0_eq]
  simp only [BP]; push_cast at hc; omega

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Where the 46 % band ends, by number of children (taxable wages in euros): 12,000 + amount / 2 %. -/
theorem band_ends : (List.range 5).map (fun k => eur 12000 + creditFull 2025 k * 50) =
    [eur 50850, eur 57000, eur 68000, eur 79000, eur 91000] := by decide

/-- A household of two adults as the model sees it: net = wages − EFKA − tax + child benefit (cents). -/
def netPair (married : Bool) (w1 w2 : Int) (kids : Nat) (kidsWith2 : Bool) : Int :=
  let p1 : Person := { wages := w1, kids := if married || !kidsWith2 then kids else 0 }
  let p2 : Person := { wages := w2, kids := if married || kidsWith2 then kids else 0 }
  let k1 := personCalc 2025 p1
  let k2 := personCalc 2025 p2
  let ben := if married then childBenefit 2 kids (benefitIncome p1 k1 + benefitIncome p2 k2)
    else childBenefit 1 kids (if kidsWith2 then benefitIncome p2 k2 else benefitIncome p1 k1)
  w1 + w2 - k1.efka - k2.efka - k1.incomeTax - k2.incomeTax + ben

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F5 (child benefit, unmarried parents): a one-earner couple with two children and 23,907 € of wages (0.9 AW).
Married, the benefit is tested on both incomes at weight 1 + 1/2 + 2 × 1/4 (category 3: 672 €). Unmarried, with
the children declared by the parent without income, it is tested on that parent's income alone at the lone-parent
weights (category 1: 1,680 €); the earner loses the children in art. 16 (−343 €). Net gain of not marrying:
665 €. (Lead: whether OPEKA treats cohabiting unmarried parents as a lone-parent family is not settled here.)
Inputs anchored in the in-force text: `anchor_GRTax_scale2020`, `anchor_GRTax_creditTaper_2025`, `anchor_GRTax_presumedCap`,
`anchor_GRTax_benefitAgeLimit_f1` and `anchor_GRTax_childBenefitAnnual_f1` (ν. 4512/2018 art. 214 par. 5-8),
`anchor_GRTax_dependantAgeLimit_f1` (ΚΦΕ art. 11 par. 1(β)), `anchor_GRTax_monthlyCeiling_f1` (ΦΕΚ Β΄ 241/2025 art. 1:
7.572,62 €). Checked against a secondary source (not anchored): `employeeRate` 13,37 % (PwC Worldwide Tax Summaries
Greece 2025, law/pwc_indother_wb2025.txt; no official text with the employee split found; F1). -/
theorem unmarried_children_gain :
    netPair false (eur 23907) 0 2 true - netPair true (eur 23907) 0 2 true = 66500 := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F4 in household terms: a married couple with two children, one earner. 34,629 € gross keeps the 672 €
benefit; 34,631 € loses it (taxable income after EFKA crosses 30,000 €): 2 € more pay, 671 € less net.
Inputs anchored in the in-force text: `anchor_GRTax_scale2020`, `anchor_GRTax_creditTaper_2025`, `anchor_GRTax_presumedCap`,
`anchor_GRTax_benefitAgeLimit_f1` and `anchor_GRTax_childBenefitAnnual_f1` (ν. 4512/2018 art. 214 par. 5-8),
`anchor_GRTax_dependantAgeLimit_f1` (ΚΦΕ art. 11 par. 1(β)), `anchor_GRTax_monthlyCeiling_f1` (ΦΕΚ Β΄ 241/2025 art. 1:
7.572,62 €). Checked against a secondary source (not anchored): `employeeRate` 13,37 % (PwC Worldwide Tax Summaries
Greece 2025, law/pwc_indother_wb2025.txt; no official text with the employee split found; F1). -/
theorem benefit_notch_household :
    netPair true (eur 34629) 0 2 false - netPair true (eur 34631) 0 2 false > eur 600 := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F6 (rent split, known): 30,000 € of gross rent owned by one spouse costs 7,575 € (art. 40 par. 4); owned in
halves, 2 × 2,587.50 = 5,175 €: co-ownership saves 2,400 €.
Inputs anchored in the in-force text: `anchor_GRTax_rentScale2020` (ΚΦΕ art. 40 par. 4 as replaced by ν. 4387/2016
art. 112 par. 7: 15 % / 35 % from 12 000 € / 45 % from 35 000 €, income 2016-2025; `rentScale 2025` = `rentScale2020`) and
`anchor_GRTax_rentDeduction` (ΚΦΕ art. 39 par. 3 α): 5 %); `rentNet` and the rounding read nothing else (checked by hand, A17). -/
theorem rent_split_gain :
    (rentScale 2025).tax Rule.unitHalfUp (rentNet (eur 30000))
      - 2 * (rentScale 2025).tax Rule.unitHalfUp (rentNet (eur 15000)) = eur 2400 := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F7 (art. 5Γ, known): a worker who moves the tax residence to Greece (not resident in 5 of the last 6 years)
pays tax on half the employment income for 7 years: on 80,000 € gross, 22,393.76 € becomes 7,250.76 €.
Inputs anchored in the in-force text: `anchor_GRTax_scale2020`, `anchor_GRTax_creditTaper_2025`, `anchor_GRTax_presumedCap`,
`anchor_GRTax_monthlyCeiling_f1` (ΦΕΚ Β΄ 241/2025 art. 1: 7.572,62 €). Checked against a secondary source (not anchored):
`employeeRate` 13,37 % (PwC Worldwide Tax Summaries Greece 2025, law/pwc_indother_wb2025.txt; F1).
(EFKA 2025 as in `unmarried_children_gain`; the 50 % of art. 5Γ is written into `personCalc`; A17.) -/
theorem art5G_gain :
    (personCalc 2025 { wages := eur 80000 }).incomeTax = 2239376 ∧
    (personCalc 2025 { wages := eur 80000, art5G := true }).incomeTax = 725076 := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F8 (owner-manager, known): 100 € of company profit paid as a dividend bears 22 % CIT (art. 58 par. 1(α))
and 5 % on the 78 € paid out (art. 40 par. 1) = 25.90 €; paid as salary to a single owner at the average wage
it bears 21.79 % employer EFKA on top (OECD 2025 ERCSSC/GEBT) plus 13.37 % employee EFKA and the 28 %
scale rate.
Inputs anchored in the in-force text: `anchor_GRTax_dividendRate` (ΚΦΕ art. 40 par. 1 as replaced by ν. 4646/2019 art. 24,
«πέντε τοις εκατό (5%)», income from 1.1.2020, unchanged in the codification in force until 9.2.2026); `divTax` reads only
`dividendRate` (checked by hand, A17). The 22 € of the statement is ΚΦΕ art. 58 par. 1 α) «είκοσι δύο τοις εκατό (22%)»
for the tax year 2021 and later (law/kfe_art058_v20251219_greece-law.md). -/
theorem dividend_route : eur 22 + (personCalc 2025 { dividends := eur 78 }).divTax = 2590 := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F10 (art. 28Α presumed minimum): a sole trader declaring 8,000 € of profit in the tenth year of business is
taxed on 12,320 € × 1.21 = 14,907.20 € (minimum wage lead 880 € × 14, unverified): 1,979.58 € instead of
720 €.
Inputs anchored in the in-force text: `anchor_GRTax_scale2020` (ΚΦΕ art. 15 par. 1 as replaced by ν. 4646/2019 art. 7,
2020-2025) and `anchor_GRTax_presumedCap` (art. 28Α par. 2, 50 000 €); with no wages and no pension, `personCalc` reads
neither the EFKA rate (0 € of wages) nor the art. 16 reduction (checked by hand, A17). The presumed minimum 14 907,20 € is
the statement's own input (880 € × 14 × 1.21), not a model parameter, and is not checked here. -/
theorem art28A_minimum :
    (personCalc 2025 { selfEmp := eur 8000, presumedMin := 1490720 }).incomeTax = 197958 ∧
    (personCalc 2025 { selfEmp := eur 8000 }).incomeTax = 72000 := by decide +kernel

-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Greece - Individual other taxes, 2025: "13.37% at the level of the employee"; F1)
#guard employeeRate 2025 = 1337

end GRTax
