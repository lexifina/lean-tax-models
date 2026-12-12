import TaxKernel
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ITTax.HomeLoan
open TaxKernel Lean

def eligibleInterest (household : Json) (claimant : Nat) : Int :=
  if claimant == 0 && TaxKernel.K.«itAssessPrincipalHomeInterest».bool household then
    100 * pos (TaxKernel.K.«homeLoanInterest».int household) else 0

def creditCents (year : Nat) (income interest : Int) : Int :=
  let ordinary := divR .halfUp (min (pos interest) 400000 * 19) 100 -- TUIR art. 15(1)(b) «4.000 euro»; D.Lgs. 446/1997 art. 49 «19 per cento».
  if year == 2026 && income > 20000000 then pos (ordinary - 44000) else ordinary -- TUIR art. 16-ter(5-bis): «superiore a 200.000 euro … 440 euro».

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard creditCents 2025 1655971 182900 == 34751
#guard creditCents 2026 1655971 182900 == 34751
#guard creditCents 2025 20000001 400001 == 76000
#guard creditCents 2026 20000000 400001 == 76000
#guard creditCents 2026 20000001 400001 == 32000
#guard creditCents 2026 20000001 182900 == 0

end ITTax.HomeLoan
