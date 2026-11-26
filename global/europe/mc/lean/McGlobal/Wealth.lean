import McGlobal.Pit

/-!
# MC 2025: Wealth family not reached (incomplete)

* 4200 Net wealth tax (none recorded): tried not read; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)
-/

namespace McGlobal.Wealth
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []


end McGlobal.Wealth
