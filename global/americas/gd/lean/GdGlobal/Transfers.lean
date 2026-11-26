import GdGlobal.Pit

/-!
# GD 2025: Transfers family — no dated statute text reached (incomplete)

* Transfer, stamp and recurrent property taxes (Property Transfer Tax Act; Property Tax Act): tried not read (texts not local); would unlock: the acts and the 2025 municipal rates.
-/

namespace GdGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (true) "Transfer, stamp and recurrent property taxes: statute not reached in a dated form (incomplete): not computed"


end GdGlobal.Transfers
