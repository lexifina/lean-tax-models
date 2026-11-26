import NiGlobal.Pit

/-!
# NI 2025: Transfers family — no dated statute text reached (incomplete)

* Transfer, stamp and recurrent property taxes (Plan de Arbitrios (IBI); Ley 822 (timbres)): tried not read (texts not local); would unlock: the acts and the 2025 municipal rates.
-/

namespace NiGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon NiGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (true) "Transfer, stamp and recurrent property taxes: statute not reached in a dated form (incomplete): not computed"


end NiGlobal.Transfers
