import ByGlobal.Pit

/-!
# BY 2025: Property family placeholder (4100 modelled in `ByGlobal.X1Property11`; 4400 declared absent in `ByGlobal.Model`)
-/

namespace ByGlobal.Property
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent := []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String := []

end ByGlobal.Property
