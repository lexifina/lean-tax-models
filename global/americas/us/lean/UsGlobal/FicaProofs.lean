import Compare.Us

/-!
# US employee FICA of the comparison adapter (`Compare.Us`), proved for every input

Moved 11 Dec 2026 from the French project's `Compare/Proofs.lean`, where they were proved about FR's vendored copy
of this adapter (retired: RETIRED.md); the definitions (`wageBase`, `oasdi`, `hospital`, `fica`) are the same here.
-/

namespace Compare.Proofs

/-! ## United States: employee FICA (§3101(a), (b)(1)) -/

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- FICA never falls when wages rise. -/
theorem fica_mono (a b : Int) (h : a ≤ b) : Compare.Us.fica a ≤ Compare.Us.fica b := by
  unfold Compare.Us.fica Compare.Us.oasdi Compare.Us.hospital TaxCode.Individual.roundDollar Compare.Us.wageBase
  have h1 : max 0 (min a 176100) ≤ max 0 (min b 176100) := by omega
  have h2 : max 0 a ≤ max 0 b := by omega
  have e1 := Int.ediv_le_ediv (show (0 : Int) < 2 * 1000 by decide) (show 2 * (62 * max 0 (min a 176100)) + 1000 ≤ 2 * (62 * max 0 (min b 176100)) + 1000 by omega)
  have e2 := Int.ediv_le_ediv (show (0 : Int) < 2 * 10000 by decide) (show 2 * (145 * max 0 a) + 10000 ≤ 2 * (145 * max 0 b) + 10000 by omega)
  omega

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Above the wage base only the 1.45 % hospital insurance grows: $1,000 more pay adds exactly $14.50, so $14 or
$15 after rounding (the 6.2 % part is fixed at $10,918). -/
theorem fica_above_base (w : Int) (h : 176100 ≤ w) :
    Compare.Us.oasdi w = 10918 ∧ Compare.Us.oasdi (w + 1000) = 10918 := by
  unfold Compare.Us.oasdi TaxCode.Individual.roundDollar Compare.Us.wageBase
  constructor <;> omega

end Compare.Proofs

-- Axioms check (moved with the theorems from the French project)
#print axioms Compare.Proofs.fica_mono
#print axioms Compare.Proofs.fica_above_base
