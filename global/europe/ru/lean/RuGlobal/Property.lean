import RuGlobal.Pit

/-!
# RU 2025: Property family not reached (incomplete)

* 4400 Real-estate transfer and stamp duties (госпошлина (no transfer tax)): tried not read; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (НК РФ гл. 32 (налог на имущество физических лиц, Москва)): tried not read; would unlock: the act and the reference municipality's 2025 rate (registry choice)

* **4100 Recurrent property tax (incomplete)**: НК РФ гл. 32 (налог на имущество физических лиц, Москва): налог на имущество физических лиц: municipal rates on cadastral value within НК ст. 406 ranges; Moscow law not read ((PwC WWTS 2025 captures on disk))
-/

namespace RuGlobal.Property
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4400 Real-estate transfer and stamp duties: not modelled (incomplete: not read)"] else [])
  ++ (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4100 Recurrent property tax: not modelled (incomplete: not read)"] else [])


end RuGlobal.Property
