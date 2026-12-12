import XkTax.Basic

/-! # Kosovo: kernel theorems instantiated; the printed table checked against its bands -/

namespace XkTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : schedule.progressive = true := by decide
theorem sched_mono : Monotone' schedule.ticks := Schedule.ticks_mono_of_progressive _ sched_progressive
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem sched_convex : Convex schedule.ticks := Schedule.ticks_convex _ sched_progressive
theorem individual_ok (a b : Int) : splitting schedule.ticks a b ≤ separate schedule.ticks a b :=
  splitting_le_separate _ sched_convex sched_mono a b

/-- The printed "192 €" at 5 400 is exactly 8 % of 2 400: the printed column equals the bands, no jump. -/
def probes : List Int := [0, 1, 2999, 3000, 3001, 5399, 5400, 5401, 10000, 100000]
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem printed_eq_bands : cumAgrees printed schedule probes = true := by decide
/-- Full jump list of the three printed rows (08/L-142): each jump 0. -/
theorem printed_no_jumps : cumJumps printed = [(0, 0), (3000, 0), (5400, 0)] := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F2: at the ten probe incomes listed (0 to 100 000 €, both sides of 3 000 and 5 400 €) the 2024 table is at most
the 2015 table; `reform_gain_above_3000` shows the 81,60 € gain at 10 000 € (the 4 % band 960-3 000 removed). Not
shown for other incomes. -/
theorem reform_not_worse_at_probes :
    ([0, 1, 2999, 3000, 3001, 5399, 5400, 5401, 10000, 100000].all fun x => schedule.ticks x ≤ schedule2015.ticks x)
      = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem reform_gain_above_3000 : schedule2015.ticks 10000 - schedule.ticks 10000 = 816 * BP / 10 := by decide

end XkTax
