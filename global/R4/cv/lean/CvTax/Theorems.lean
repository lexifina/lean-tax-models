import CvTax.Basic

/-! # Cabo Verde: kernel theorems instantiated; splitting proved; the whole-income reading of art. 46.º measured -/

namespace CvTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide
theorem sched_mono : Monotone' sched.ticks := Schedule.ticks_mono_of_progressive _ sched_progressive
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem sched_convex : Convex sched.ticks := Schedule.ticks_convex _ sched_progressive
/-- Art. 45.º 2. (quociente conjugal): splitting never costs a married couple more than separate assessment. -/
theorem split_ok (a b : Int) : splitting sched.ticks a b ≤ separate sched.ticks a b :=
  splitting_le_separate _ sched_convex sched_mono a b

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F1: a one-earner married couple with 3 000 000 CVE pays 157 300 CVE less than the same earner single
(a second mínimo de existência and splitting, which halves the income taxed at 27,5 %). -/
theorem marriage_bonus : irps 1 3000000 0 - irps 2 3000000 0 = 157300 := by decide

/-- F2 (statute ambiguity): if art. 46.º 1. is read as a rate on the whole income ("16,5% para rendimentos até
960.000$00; 23,1% para rendimentos superiores a 960.000$00"), one escudo above 960 000 of taxable income costs
63 360 CVE (6,6 % of 960 000). -/
def wholeRate (x : Int) : Int :=
  if x ≤ 960000 then x * 1650 / BP else if x ≤ 1800000 then x * 2310 / BP else x * 2750 / BP
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem whole_rate_notch : wholeRate 960001 - wholeRate 960000 = 63360 := by decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The model's `whole` reading is the slab tariff `wholeRate` above (readings.json CV-1). -/
theorem whole_reading_eq (x : Int) (hx : 0 ≤ x) : taxOn x .whole = wholeRate x := by
  simp only [taxOn, wholeRateTax, wholeRate, pos_of_nonneg hx]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The readings agree up to the first threshold: at or below 960 000 of taxable income both charge 16,5 %. -/
theorem readings_agree_low (x : Int) (hx : 0 ≤ x) (hl : x ≤ 960000) : taxOn x .band = taxOn x .whole := by
  have ht : sched.ticks x = x * 1650 := by
    simp [Schedule.ticks, sched, Schedule.ofList, bandsTicks, pos]; omega
  simp only [taxOn, wholeRateTax, divR, pos_of_nonneg hx, ite_eq_left_iff, hl, ht]
  simp

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Where the readings part: a single taxpayer, no dependants, collectable income 1 180 001 CVE (960 001 after the
mínimo de existência of art. 46.º 2.): 158 400 CVE under `band`, 221 760 under `whole` (63 360 CVE apart). -/
theorem readings_differ : irps 1 1180001 0 = 158400 ∧ irps 1 1180001 0 .whole = 221760 := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- The dependant credit is capped at five persons (25 000 CVE). -/
theorem dependant_cap : irps 1 2000000 5 = irps 1 2000000 8 := by decide

end CvTax
