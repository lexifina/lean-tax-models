import VaGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# VA 2025: Property family not reached (grade C)

* 4400 Real-estate transfer and stamp duties (none known (not cited)): tried not read in the P5 pass; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (none known (not cited)): tried not read in the P5 pass; would unlock: the act and the reference municipality's 2025 rate (registry choice)
-/

namespace VaGlobal.Property
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4400 Real-estate transfer and stamp duties: not modelled (grade C: not read in the P5 pass)"] else [])
  ++ (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4100 Recurrent property tax: not modelled (grade C: not read in the P5 pass)"] else [])
  ++ (if !(TaxKernel.K.«documents».arr g.raw).isEmpty then
        ["4400 Document duties: not modelled (document facts do not establish registration in the Registro degli atti privati or another applicable duty event)"]
      else [])


end VaGlobal.Property
