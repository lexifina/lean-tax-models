import GRTax.Country
import TaxKernel.WellFormed

/-! # The kernel's generic theorems instantiated for Greece, and properties the statute claims -/

namespace GRTax
open TaxKernel

/-! ## Art. 15 scale (2020-2025) -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem scale_progressive : scale2020.progressive = true := by decide
theorem scale_mono : Monotone' scale2020.ticks := Schedule.ticks_mono_of_progressive _ scale_progressive
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem scale_convex : Convex scale2020.ticks := Schedule.ticks_convex _ scale_progressive
theorem scale_no_jump {x y : Int} (h : x ≤ y) : scale2020.ticks y - scale2020.ticks x ≤ scale2020.maxRate * (y - x) :=
  (Schedule.ticks_lipschitz_of_progressive _ scale_progressive h).2
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The average rate never exceeds the 44 % top rate. -/
theorem scale_le_top {x : Int} (h : 0 ≤ x) : scale2020.ticks x ≤ 4400 * x := by
  have := Schedule.ticks_le_maxRate_mul _ scale_progressive h
  have e : scale2020.maxRate = 4400 := by decide
  rwa [e] at this
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Spouses are assessed separately (art. 67 par. 4(α)): aggregating a couple's income on one scale would never
cost less (kernel `separate_le_joint`). -/
theorem separate_le_aggregate {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    separate scale2020.ticks a b ≤ joint scale2020.ticks a b :=
  separate_le_joint _ scale_convex (by decide) ha hb

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The 2026 scale depends on the age only through the three brackets of art. 15 par. 1 (up to 25, 26-30, older):
ages 20, 28 and 40 represent them. -/
theorem scale2026_age_rep (k a : Nat) :
    scale2026 k a = scale2026 k (if a ≤ 25 then 20 else if a ≤ 30 then 28 else 40) := by
  by_cases h1 : a ≤ 25
  · simp [scale2026, h1]
  · by_cases h2 : a ≤ 30
    · simp [scale2026, h1, h2]
    · simp [scale2026, h1, h2]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- From 13 children on the 2026 scale no longer changes: the third band's rate (18 % for four children, two points
less for each further child) has reached 0 %. -/
theorem scale2026_kids_cap (k a : Nat) (hk : 13 ≤ k) : scale2026 k a = scale2026 13 a := by
  have e1 : 4 ≤ k := by omega
  have e2 : k ≠ 0 := by omega
  have e3 : ¬ (k ≤ 4) := by omega
  have e4 : max 0 (1800 - 200 * ((k : Int) - 4)) = 0 := by omega
  simp only [scale2026, e1, e2, e3, e4, if_true, if_false, ge_iff_le]
  simp

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The 2026 scales (ν. 5246/2025) are progressive for every number of children and every age: by
`scale2026_age_rep` and `scale2026_kids_cap` the check of 0 to 13 children at ages 20, 28 and 40 covers every case
(was: 0 to 8 children at the three ages only). -/
theorem scale2026_progressive (k a : Nat) : (scale2026 k a).progressive = true := by
  rw [scale2026_age_rep]
  have hfin : ∀ k, k < 14 → ∀ a ∈ [20, 28, 40], (scale2026 k a).progressive = true := by decide
  by_cases hk : k < 14
  · apply hfin k hk; split <;> (try split) <;> simp
  · rw [scale2026_kids_cap k _ (by omega)]
    apply hfin 13 (by decide); split <;> (try split) <;> simp

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- L005 witness: a household with two children, aged 35. -/
example : (scale2026 2 35).progressive = true := scale2026_progressive 2 35

/-! ## Art. 40 par. 4: the separate rent scale -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem rent_progressive : rentScale2020.progressive = true := by decide
theorem rent_convex : Convex rentScale2020.ticks := Schedule.ticks_convex _ rent_progressive
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Splitting a rent between co-owning spouses never costs more than one spouse holding it all (kernel
`splitting_le_separate` read the other way: separate taxation of halves ≤ one owner). -/
theorem rent_split_le_one_owner {r : Int} (h : 0 ≤ r) :
    rentScale2020.ticks (r - r / 2) + rentScale2020.ticks (r / 2) ≤ rentScale2020.ticks r + rentScale2020.ticks 0 := by
  have := separate_le_joint _ rent_convex (by decide) (show 0 ≤ r - r / 2 by omega) (show 0 ≤ r / 2 by omega)
  have h0 : rentScale2020.ticks 0 = 0 := by decide
  unfold separate joint at this; rw [show r - r / 2 + r / 2 = r by omega] at this; omega

/-! ## Art. 16: the reduction and its taper -/

def taper0 : Taper := { full := eur 777, start := eur 12000, num := 2, den := 100 }

-- provenance: property (well-formedness of the parameter record)
theorem taper0_valid : TaxKernel.Taper.wf taper0 = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem taper0_eq : creditTaper 2025 0 = taper0 := rfl
theorem taper0_wf : taper0.WellFormed := by unfold Taper.WellFormed taper0; decide
theorem credit_le_full (x : Int) : (creditTaper 2025 0).amount x ≤ eur 777 := by
  rw [taper0_eq]; exact Taper.amount_le_full _ taper0_wf x
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem credit_antitone {x y : Int} (h : x ≤ y) : (creditTaper 2025 0).amount y ≤ (creditTaper 2025 0).amount x := by
  rw [taper0_eq]; exact Taper.amount_antitone _ taper0_wf h

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The METR band of art. 16 par. 2: between 12,000 € and 20,000 € of taxable wages (the 22 % band), one more
euro of wages costs 22 % on the scale plus 2 % of lost reduction = 24 % (in ticks: 100 cents × 2,400 bp). -/
theorem taper_band_24 {x : Int} (h1 : eur 12000 ≤ x) (h2 : x + 100 ≤ eur 20000) :
    (scale2020.ticks (x + 100) - BP * (creditTaper 2025 0).amount (x + 100))
      - (scale2020.ticks x - BP * (creditTaper 2025 0).amount x) = 2400 * 100 := by
  have hc : scale2020.ticks (x + (100 : Nat)) - scale2020.ticks x = 2200 * (100 : Nat) := by
    apply Schedule.ticks_const_rate
    intro i hi1 hi2
    simp only [eur] at h1 h2
    simp only [Schedule.rate, scale2020, eur, Schedule.ofList, bandsRate, List.map]
    repeat (first | split | omega)
  have hs : taper0.start ≤ x := by simp only [taper0]; exact h1
  have hin : taper0.floor < taper0.amount (x + taper0.den) := by
    simp only [taper0, Taper.amount, Taper.reduction, divR, pos, eur] at h1 h2 ⊢; omega
  have ha : taper0.amount (x + 100) = taper0.amount x - 2 := Taper.amount_step taper0 taper0_wf hs hin
  rw [taper0_eq]
  simp only [BP]; push_cast at hc; omega

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Where the reduction is used up: at 50,850 € of taxable wages without children (12,000 + 777 / 2 %). -/
theorem taper0_end : taper0.amount (eur 50850) = 0 ∧ taper0.amount (eur 50850 - 100) = 2 := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F2 (statute fault): the art. 16 par. 1 list gives 1,780 € for five children, while the unchanged next sentence
("+220 for each child after the fourth") gives 1,580 + 220 = 1,800 €. -/
theorem five_children_conflict : credit2024 5 = eur 1780 ∧ credit2024literal 5 = eur 1800 := by decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Where the art. 16 readings part (readings.json GR-1): from tax year 2024, the same for fewer than five children,
and exactly 20 € more under the literal third sentence for every family with five or more. -/
theorem art16_readings (year kids : Nat) (hy : 2024 ≤ year) :
    creditFull year kids false .literal - creditFull year kids = (if 5 ≤ kids then eur 20 else 0) := by
  have h : (year ≥ 2024 || (false && year = 2023)) = true := by simp; omega
  simp only [creditFull, h, ↓reduceIte, credit2024literal]
  match kids with
  | 0 | 1 | 2 | 3 | 4 => simp
  | n + 5 => simp [credit2024, eur]; omega

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- F3: the 2024 reform raised the one-child amount by 90 € (810 → 900) and the four-child amount by 240 € (1,340 →
1,580). -/
theorem credit_2023_vs_2024 :
    (List.range 6).map (fun k => credit2024 k - credit2020 k) = [0, 9000, 22000, 22000, 24000, 22000] := by decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- With five or more children the reduction is not withdrawn at all (art. 16 par. 2, last sentence). -/
theorem five_no_taper (x : Int) : (creditTaper 2025 5).amount x = eur 1780 := by
  simp [creditTaper, Taper.fixed, Taper.amount, Taper.reduction, divR, pos, credit2024, creditFull, eur] <;> omega

/-! ## EFKA -/

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Above the ceiling (12 × 7,572.62 €, ν. 4387/2016 art. 38 par. 2) the employee pays exactly 13.37 % of the ceiling. -/
theorem efka_above_ceiling {x : Int} (h : payments * monthlyCeiling ≤ x) :
    (efka 2025).ticks x = 1337 * (payments * monthlyCeiling) := by
  have := Contribution.ticks_above_ceiling (efka 2025) (by decide) h (by simp [efka, payments, monthlyCeiling] at h ⊢; omega)
  rw [this]; decide

/-! ## Child benefit: a notch -/

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F4: a married couple with two children whose income before tax after contributions passes 30,000 € by one
cent (two cents, at the model's cent resolution) loses the whole 672 € a year of child benefit (equivalised 15,000 € at weight 1 + 1/2 + 1/4 + 1/4). -/
theorem benefit_cliff : childBenefit 2 2 (eur 30000) = eur 672 ∧ childBenefit 2 2 (eur 30000 + 2) = 0 := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- The lone-parent weight (first child 1/2) moves a lone parent of two to the 10,000 € category limit at
17,500 €, a couple of two at 20,000 €. -/
theorem benefit_category_edges :
    childBenefit 1 2 (eur 17500) = eur 1008 ∧ childBenefit 1 2 (eur 17500 + 2) = eur 672 ∧
    childBenefit 2 2 (eur 20000) = eur 1008 ∧ childBenefit 2 2 (eur 20000 + 2) = eur 672 := by decide

end GRTax
