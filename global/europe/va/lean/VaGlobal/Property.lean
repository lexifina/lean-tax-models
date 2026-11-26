import VaGlobal.Pit

/-!
# VA 2025: Property family not reached (incomplete)

* 4400 Real-estate transfer and stamp duties (none known (not cited)): tried not read; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (none known (not cited)): tried not read; would unlock: the act and the reference municipality's 2025 rate (registry choice)
-/

namespace VaGlobal.Property
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4400 Real-estate transfer and stamp duties: not modelled (incomplete: not read)"] else [])
  ++ (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4100 Recurrent property tax: not modelled (incomplete: not read)"] else [])
  ++ (if !(arrField g.raw "documents").isEmpty then
        ["4400 Document duties: not modelled (document facts do not establish registration in the Registro degli atti privati or another applicable duty event)"]
      else [])


end VaGlobal.Property
