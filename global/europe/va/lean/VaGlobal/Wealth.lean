import VaGlobal.Pit

/-!
# VA 2025: Wealth family not reached (incomplete)

* 4300 Inheritance and gift tax (none known (not cited)): tried not read; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (none known (not cited)): tried not read; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)
-/

namespace VaGlobal.Wealth
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.transfers.isEmpty || !g.assets.isEmpty then ["4300 Inheritance and gift tax: not modelled (incomplete: not read)"] else [])
  ++ (if !g.transfers.isEmpty || !g.assets.isEmpty then ["4200 Net wealth tax: not modelled (incomplete: not read)"] else [])


end VaGlobal.Wealth
