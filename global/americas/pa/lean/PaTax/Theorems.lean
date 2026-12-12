import PaTax.Basic

namespace PaTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem bands_progressive : art700Bands.progressive = true := by decide
theorem bands_mono : Monotone' art700Bands.ticks := Schedule.ticks_mono_of_progressive _ bands_progressive
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem bands_convex : Convex art700Bands.ticks := Schedule.ticks_convex _ bands_progressive
theorem individual_ok (a b : Int) : splitting art700Bands.ticks a b ≤ separate art700Bands.ticks a b :=
  splitting_le_separate _ bands_convex bands_mono a b
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- The printed B/. 5.850 is exactly 15 % of B/. 39.000: no jump at B/. 50.000 (full jump list of the three art. 700
rows, each jump 0). -/
theorem art700_no_jump : cumJumps art700 = [(0, 0), (11000, 0), (50000, 0)] := by decide

end PaTax
