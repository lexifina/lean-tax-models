import CrGlobal.Pit

/-!
# CR 2025: Transfers family — no dated statute text reached (incomplete)

* Transfer, stamp and recurrent property taxes (Ley 7509 (bienes inmuebles 0,25 %); Ley 6999 (traspaso 1,5 %)): tried not read (texts not local); would unlock: the acts and the 2025 municipal rates.
-/

namespace CrGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon CrGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_g : CanonGlobal) : List String :=
  []


end CrGlobal.Transfers
