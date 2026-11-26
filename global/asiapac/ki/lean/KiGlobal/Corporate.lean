import KiGlobal.Pit

/-!
# Kiribati 2025: corporate tax (1200): not reached

Income Tax Act 1990 (PacLII ki_ita116): textnot read for rates.
-/

namespace KiGlobal.Corporate
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  []

#guard absent.length == 0

end KiGlobal.Corporate
