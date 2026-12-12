import GwTax.Basic

namespace GwTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem marginal_mono : Monotone' ipMarginal.ticks := Schedule.ticks_mono_of_progressive _ marginal_progressive
theorem marginal_convex : Convex ipMarginal.ticks := Schedule.ticks_convex _ marginal_progressive
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem self_mono : Monotone' selfSchedule.ticks := Schedule.ticks_mono_of_progressive _ self_progressive
/-- The art. 27(1) table in force (Lei 1/2022 art. 12, parcela 21.927 from 400.501) no longer falls at 400.500: one
franc more a month costs nothing. (Lei 1/2021 art. 10 printed the parcela 37.947 there, and the tax fell by 16.020;
this theorem stated that fall until 11 Dec 2026.) -/
theorem printed_table_no_fall : ipMonth 400500 = ipMonth 400501 := by decide

end GwTax
