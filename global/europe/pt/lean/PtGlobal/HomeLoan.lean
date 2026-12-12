import TaxKernel.Canon
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace PtGlobal.HomeLoan
open TaxKernel Lean

def eligibleInterest (household : Json) : Int :=
  let contractYear := TaxKernel.K.«pt_homeLoanContractYear».int household
  if 0 < contractYear ∧ contractYear ≤ 2011 then  -- CIRS art. 78.º-E n.º 1 b): “por contratos celebrados até 31 de dezembro de 2011”.
    max 0 (TaxKernel.K.«homeLoanInterest».int household)
  else 0

def unmarriedPayments (household : Json) (total : Int) : List Int :=
  let first := match household.getObjVal? TaxKernel.K.«pt_homeLoanInterestPaidCents1».name with
    | .ok amount => amount.getInt?.toOption
    | .error _ => some ((total + 1) / 2)
  match first with
  | some paid => if 0 ≤ paid ∧ paid ≤ total then [paid, total - paid] else []
  | none => []

end PtGlobal.HomeLoan
