import PaGlobal.Pit

/-!
# PA 2025: Transfers family — no dated statute text reached (incomplete)

* Transfer, stamp and recurrent property taxes (Código Fiscal (inmuebles, transferencia 2 %)): tried not read (texts not local); would unlock: the acts and the 2025 municipal rates.
-/

namespace PaGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon PaGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  []


end PaGlobal.Transfers
