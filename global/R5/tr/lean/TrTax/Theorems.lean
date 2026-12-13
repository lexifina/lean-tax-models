import TrTax.Basic

/-! # Türkiye: kernel theorems instantiated, and the printed tariff checked against its bands -/

namespace TrTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem tariff_progressive : tariffTL.progressive = true := by decide
theorem wageTariff_progressive : wageTariffTL.progressive = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem tariffK_progressive : tariff.progressive = true := by decide
theorem wageTariffK_progressive : wageTariff.progressive = true := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem wageT_mono : Monotone' wageTariff.ticks := Schedule.ticks_mono_of_progressive _ wageTariffK_progressive
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem wage_convex : Convex wageTariff.ticks := Schedule.ticks_convex _ wageTariffK_progressive
theorem gen_convex : Convex tariff.ticks := Schedule.ticks_convex _ tariffK_progressive

/-- The printed column "tax at the lower limit" of Tebliğ 41166 m. 3 (3) equals the band sums exactly, for both
tariffs (no rounding in the printed column, unlike CO ET art. 241). Checked at every threshold and between. -/
def probes : List Int := [0, 1, 157999, 158000, 158001, 329999, 330000, 330001, 799999, 800000, 800001,
  1199999, 1200000, 1200001, 4299999, 4300000, 4300001, 10000000]
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem printed_eq_bands : cumAgrees printedTL tariffTL probes = true := by decide
theorem printedWage_eq_bands : cumAgrees printedWageTL wageTariffTL probes = true := by decide
/-- The printed rows of the two tariffs of Tebliğ 41166 m. 3 (3) (thresholds 0, 158.000, 330.000, 800.000 / 1.200.000
and 4.300.000 TL) each continue the row below without a jump: the jump list is written out in full, one entry per
printed threshold, so the check cannot pass on a shortened table. -/
theorem printed_no_jumps :
    cumJumps printedTL = [(0, 0), (158000, 0), (330000, 0), (800000, 0), (4300000, 0)] := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem printedWage_no_jumps :
    cumJumps printedWageTL = [(0, 0), (158000, 0), (330000, 0), (1200000, 0), (4300000, 0)] := by decide
/-- The probes contain every printed threshold of both tables, with the TL below and above it (read from the tables,
not retyped), so `printed_eq_bands` and `printedWage_eq_bands` check every threshold. -/
theorem probes_cover : ∀ r ∈ printedTL ++ printedWageTL, r.lo ∈ probes ∧ r.lo + 1 ∈ probes := by decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The wage tariff never taxes more than the general tariff, for every base `x` (its 27 % band is longer: the two
agree up to 800.000 TL, the general tariff then charges 35 % where the wage tariff charges 27 %, and both charge
35 % / 40 % above 1.200.000 / 4.300.000 TL). -/
theorem wage_le_general (x : Int) : wageTariffTL.ticks x ≤ tariffTL.ticks x := by
  simp only [Schedule.ticks, wageTariffTL, tariffTL, Schedule.ofList, List.map, bandsTicks, pos]
  omega

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Splitting a wage base between two persons never costs more than one person earning both (convex tariff). -/
theorem individual_ok (a b : Int) : splitting wageTariff.ticks a b ≤ separate wageTariff.ticks a b :=
  splitting_le_separate _ wage_convex wageT_mono a b

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The minimum-wage exemption written as an exempt tax (kernel `exemptTaxOf`): never more than the tax. -/
theorem wage_nonneg (y : Int) : 0 ≤ wageTariff.ticks y :=
  Schedule.ticks_nonneg _ (by unfold Schedule.RatesNonneg; decide) (by unfold Schedule.LosNonneg; decide) y
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem exemption_le (e x : Int) : exemptTaxOf wageTariff.ticks e x ≤ wageTariff.ticks x :=
  exemptTaxOf_le _ wage_nonneg e x

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Cumulative withholding telescopes: the year's instalments sum to the tariff on the year's base. -/
theorem cumulative_sum (p : Int) (cs : List Int) :
    listSum (cumWithholdings wageT p cs) = wageT (lastOr p cs) - wageT p :=
  cumWithholdings_sum wageT p cs

end TrTax
