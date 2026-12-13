import QaTax.Basic

/-! # Qatar: statements about the model (no `sorry`) -/

namespace QaTax
open TaxKernel
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem incomeTax_zero (c : HouseholdLine) : (out c).incomeTax = 0 := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem pension_above_ceiling {x : Int} (h : 1200000 ≤ x) : pension.ticks x = 700 * 1200000 := by
  have := Contribution.ticks_above_ceiling pension (by decide) h
    (by simp [pension, Contribution.flatCapped, ceiling]; omega)
  rw [this]; decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pension.amount 240000 = 16800
#guard pension.amount 2000000 = 84000

/- Law1/2022 art. 11 (1): 7 % up to 100 000 x 12 = 1 200 000. 7 % x 777 777 = 54 444.39 -> 54 444;
above the cap 7 % x 1 200 000 = 84 000. Art. 3 (1): under 18 nothing; 18 years, 500 000: 35 000.
Art. 13 protected salary 150 000 a month: ceiling 1 800 000, 7 % x 1 800 000 = 126 000 on wages 2 000 000. -/
-- provenance: statute (Law1/2022 arts. 3 (1), 11 (1), 13; arithmetic in the docstring)
#guard pension.amount 777777 == 54444 && pension.amount 1234567 == 84000
-- provenance: statute (Law1/2022 art. 3 (1) age 18 boundary)
#guard personSI { age := 17, wages := 500000 } == 0 && personSI { age := 18, wages := 500000 } == 35000
-- provenance: statute (Law1/2022 arts. 11 (1), 13 protected salary; art. 3 (1))
#guard personSIWith { id := "h", year := 2026, raw := Lean.Json.mkObj [("qaSocialProfile", "protectedSalary"), ("qaSocialProtectedMonthlySalary", (150000 : Int))] } { age := 30, wages := 2000000 } == 126000 && personSIWith { id := "h", year := 2026, raw := Lean.Json.mkObj [("qaSocialProfile", "protectedSalary"), ("qaSocialProtectedMonthlySalary", (150000 : Int))] } { age := 17, wages := 2000000 } == 0
-- provenance: statute (Law1/2022 art. 13: above 100 000 only)
#guard protectedMonthlyFrom (Lean.Json.mkObj [("qaSocialProfile", "protectedSalary"), ("qaSocialProtectedMonthlySalary", (100001 : Int))]) == some 100001 && protectedMonthlyFrom (Lean.Json.mkObj [("qaSocialProfile", "protectedSalary"), ("qaSocialProtectedMonthlySalary", (100000 : Int))]) == none

end QaTax
