import AdTax.Basic
import TaxKernel.WellFormed

/-! # Andorra: the effective tariff of the 10 % tax with the art. 46 bonus -/

namespace AdTax
open TaxKernel

/-- The effective tariff on the general base of a single person (no children): 0 % to 24 000, 5 % to 40 000, 10 %
above, as a kernel schedule. -/
def effective : Schedule := Schedule.ofList [(0, 0), (24000, 500), (40000, 1000)]

-- provenance: property (well-formedness of the parameter record)
theorem effective_valid : TaxKernel.Schedule.wf effective = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem effective_progressive : effective.progressive = true := by decide
theorem effective_mono : Monotone' effective.ticks := Schedule.ticks_mono_of_progressive _ effective_progressive
theorem effective_convex : Convex effective.ticks := Schedule.ticks_convex _ effective_progressive

/-- The literal rules (art. 35, 41, 46, 47) equal the effective tariff on probes across the bands. -/
def probes : List Int := [0, 1000, 23999, 24000, 24001, 30000, 39999, 40000, 40001, 60000, 200000]
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- At the 11 probe incomes listed (0 to 200 000, both sides of 24 000 and 40 000) the literal rules give the
effective tariff's tax, to the cent. Not shown for other incomes. -/
theorem literal_eq_effective_at_probes :
    ([0, 1000, 23999, 24000, 24001, 30000, 39999, 40000, 40001, 60000, 200000].all fun g => divR .halfUp (person g personalMin 0).tax 100 == divR .halfUp (effective.ticks g) BP) = true := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F1 (historical750-euro amount): with children the reductions lower the 10 % quota but the bonus keeps being computed on the base less 24 000 €
only (art. 46), so above 40 000 € each 750 € child reduction is worth 75 €, and between 24 000 and 40 000 € it is
worth 75 € minus nothing: the bonus does not shrink. -/
theorem child_worth_75 : (person 50000 personalMin 0).tax - (person 50000 (personalMin + 750) 0).tax = 7500 := by decide

-- provenance: statute (Llei 5/2014 arts. 35, 41, 46: 0 % to 24 000, 5 % from 24 000 to 40 000, 10 % above; in bp-euros: 31 234 -> (31 234 - 24 000) * 500 = 3 617 000 (361,70 EUR); 54 321 -> 16 000 * 500 + 14 321 * 1000 = 22 321 000 (2 232,10 EUR); 23 999 -> 0)
#guard [23999, 31234, 54321].map effective.ticks == [0, 3617000, 22321000]

end AdTax
