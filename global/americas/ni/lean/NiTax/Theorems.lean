import NiTax.Basic

namespace NiTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem bands_progressive : art23Bands.progressive = true := by decide
theorem bands_mono : Monotone' art23Bands.ticks := Schedule.ticks_mono_of_progressive _ bands_progressive
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem bands_convex : Convex art23Bands.ticks := Schedule.ticks_convex _ bands_progressive
theorem individual_ok (a b : Int) : splitting art23Bands.ticks a b ≤ separate art23Bands.ticks a b :=
  splitting_le_separate _ bands_convex bands_mono a b
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- The printed "impuesto base" column equals the band sums exactly: the full jump list of the five art. 23 rows
(Ley 822), each jump 0. -/
theorem art23_no_jump :
    cumJumps art23 = [(0, 0), (100000, 0), (200000, 0), (350000, 0), (500000, 0)] := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem art23_is_bands : cumAgrees art23 art23Bands [0, 100000, 150000, 200000, 350000, 500000, 900000] = true := by decide

end NiTax
