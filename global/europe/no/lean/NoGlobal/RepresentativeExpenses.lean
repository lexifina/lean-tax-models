import NoGlobal.InboundPosting

namespace NoGlobal.RepresentativeExpenses
open TaxKernel TaxKernel.Global Lean

def netOfVerifiedRefund (year : Nat) (wages : Int) (raw : Json) : Int :=
  if (year != 2025 && year != 2026) || InboundPosting.applies year raw then wages else
  let claim := raw.getObjValD "noRepresentativeExpenseRefund"
  let amount := intField claim "amount"
  if 0 < amount && amount <= wages && boolField claim "verifiedReceiptedOfficeCostsIncludedInWages" then
    wages - amount
  else wages

end NoGlobal.RepresentativeExpenses
