import SvGlobal.Pit

/-!
# SV 2025: Transfers family — no dated statute text reached (incomplete)

* Transfer, stamp and recurrent property taxes (Ley de transferencia de bienes raíces 3 %): tried not read (texts not local); would unlock: the acts and the 2025 municipal rates.
-/

namespace SvGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon SvGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  []


end SvGlobal.Transfers
