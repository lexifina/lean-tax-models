import PgTax.Basic

namespace PgTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem table1_mono : Monotone' table1.ticks := Schedule.ticks_mono_of_progressive _ table1_progressive
theorem table1_convex : Convex table1.ticks := Schedule.ticks_convex _ table1_progressive
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem split_ok (a b : Int) : splitting table1.ticks a b ≤ separate table1.ticks a b :=
  splitting_le_separate _ table1_convex table1_mono a b

end PgTax
