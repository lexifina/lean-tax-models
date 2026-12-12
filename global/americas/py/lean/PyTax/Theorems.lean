import PyTax.Basic

namespace PyTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem art69_progressive : art69.progressive = true := by decide
theorem art69_mono : Monotone' art69.ticks := Schedule.ticks_mono_of_progressive _ art69_progressive
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem art69_convex : Convex art69.ticks := Schedule.ticks_convex _ art69_progressive
theorem individual_ok (a b : Int) : splitting art69.ticks a b ≤ separate art69.ticks a b :=
  splitting_le_separate _ art69_convex art69_mono a b

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- **PY-F1 (statute-visible notch).** Arts. 62 and 69: the IRP is due on the whole renta neta once the income
passes G 80.000.000, nothing at or below it. The test leaves out the worker's 9 % IPS (art. 63; DNIT: "para el
cálculo del monto no alcanzado de ochenta millones ... excepto ... los aportes del trabajador"), so it is crossed at
a wage of G 87.912.089, where one guarani of extra wage costs G 6.700.000 of tax (no expenses claimed). Until 11 Dec
2026 this was stated at a gross wage of G 80.000.001 (G 6.052.000). -/
theorem threshold_notch : (person 87912089 0 0).tax - (person 87912088 0 0).tax = 6700000 := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Documented personal expenses can bring the renta neta of a wage to zero (art. 64 sets no cap): a wage of
G 500.000.000 with as much documented spending pays no IRP. -/
theorem expenses_cancel : (person 500000000 0 500000000).tax = 0 := by decide

end PyTax
