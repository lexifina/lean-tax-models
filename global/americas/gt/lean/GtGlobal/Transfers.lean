import GtGlobal.Pit

/-!
# GT 2025: Transfers family — no dated statute text reached (incomplete)

* Transfer, stamp and recurrent property taxes (Decreto 37-92 (timbres 3 %); IUSI (Decreto 15-98)): tried not read (texts not local); would unlock: the acts and the 2025 municipal rates.
-/

namespace GtGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon GtGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  []


end GtGlobal.Transfers
