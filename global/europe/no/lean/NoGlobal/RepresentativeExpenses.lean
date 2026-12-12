import NoGlobal.InboundPosting
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NoGlobal.RepresentativeExpenses
open TaxKernel TaxKernel.Global Lean

def netOfVerifiedRefund (year : Nat) (wages : Int) (raw : Json) : Int :=
  if (year != 2025 && year != 2026) || InboundPosting.applies year raw then wages else
  let claim := raw.getObjValD TaxKernel.K.«noRepresentativeExpenseRefund».name
  let amount := TaxKernel.K.«amount».int claim
  if 0 < amount && amount <= wages && TaxKernel.K.«verifiedReceiptedOfficeCostsIncludedInWages».bool claim then
    wages - amount
  else wages

end NoGlobal.RepresentativeExpenses
