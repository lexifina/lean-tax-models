import AgTax.Basic

/-! # Antigua and Barbuda: statements about the model (no `sorry`) -/

namespace AgTax
open TaxKernel
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem incomeTax_zero (c : HouseholdLine) : (out c).incomeTax = 0 := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem ss_above_ceiling {x : Int} (h : 78000 ≤ x) : ssPrivate.ticks x = 700 * 78000 := by
  have := Contribution.ticks_above_ceiling ssPrivate (by decide) h
    (by simp [ssPrivate, Contribution.flatCapped, ceiling]; omega)
  rw [this]; decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Below the ceiling an employee under 60 pays 10.5 % (7 % social security + 3.5 % medical benefits). -/
theorem combined_below_ceiling : ssPrivate.amount 60000 + mbUnder60.amount 60000 = 6300 := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ssPrivate.amount 100000 = 5460
#guard mbUnder60.amount 100000 = 3500

-- provenance: statute (S.I. 60 of 2016 reg. 4(1)(b)(ii) and Schedule 1 row 2025: private employee 7 %; reg. 4(1)(a)(ii) "to a maximum of 15% by 1st January, 2025", public employee 15 % - 9 % = 6 %; Schedule 2: "$6,500.00 per month" = 78,000 a year; "Under the age of 16 NIL")
/- 54,321 x 7 % = 3,802.47 -> 3,802; x 6 % = 3,259.26 -> 3,259; 123,457 above the ceiling: 78,000 x 7 % = 5,460, x 6 % = 4,680; age 15: 0. -/
#guard ss false { age := 40, wages := 54321 } == 3802 ∧ ss true { age := 40, wages := 54321 } == 3259 ∧
  ss false { age := 16, wages := 123457 } == 5460 ∧ ss true { age := 16, wages := 123457 } == 4680 ∧
  ss false { age := 15, wages := 54321 } == 0

-- provenance: statute (Medical Benefits Regulations 2011 reg. 17(2) "16 years or over but who has not attained 60 years of age shall be 3½%"; reg. 17(3) "60 years or over but who has not attained 70 years of age shall be 2½%")
/- 123,457 x 3.5 % = 4,320.995 -> 4,320 (ages 16, 59); x 2.5 % = 3,086.425 -> 3,086 (ages 60, 69); ages 15 and 70: 0. -/
#guard mb { age := 15, wages := 123457 } == 0 ∧ mb { age := 16, wages := 123457 } == 4320 ∧
  mb { age := 59, wages := 123457 } == 4320 ∧ mb { age := 60, wages := 123457 } == 3086 ∧
  mb { age := 69, wages := 123457 } == 3086 ∧ mb { age := 70, wages := 123457 } == 0

-- provenance: property (the model reports the pensionable-age rule it does not apply from age 60 with wages; Age Pensions and Grants Regulations 2013 not read)
#guard ((out { id := "p", adults := [{ age := 60, wages := 1000 }] }).unsupported.any (·.startsWith "social security liability")) &&
  !((out { id := "p", adults := [{ age := 59, wages := 1000 }] }).unsupported.any (·.startsWith "social security liability"))

end AgTax
