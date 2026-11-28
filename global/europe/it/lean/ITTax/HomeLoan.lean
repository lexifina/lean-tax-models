import TaxKernel

namespace ITTax.HomeLoan
open TaxKernel Lean

def eligibleInterest (household : Json) (claimant : Nat) : Int :=
  if claimant == 0 && boolField household "itAssessPrincipalHomeInterest" then
    100 * pos (intField household "homeLoanInterest") else 0

def creditCents (year : Nat) (income interest : Int) : Int :=
  let ordinary := divR .halfUp (min (pos interest) 400000 * 19) 100 -- TUIR art. 15(1)(b) «4.000 euro»; D.Lgs. 446/1997 art. 49 «19 per cento».
  if year == 2026 && income > 20000000 then pos (ordinary - 44000) else ordinary -- TUIR art. 16-ter(5-bis): «superiore a 200.000 euro … 440 euro».

#guard creditCents 2025 1655971 182900 == 34751
#guard creditCents 2026 1655971 182900 == 34751
#guard creditCents 2025 20000001 400001 == 76000
#guard creditCents 2026 20000000 400001 == 76000
#guard creditCents 2026 20000001 400001 == 32000
#guard creditCents 2026 20000001 182900 == 0

end ITTax.HomeLoan
