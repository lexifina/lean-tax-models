import PtGlobal.Pit

/-!
# PT 2025: Wealth family not reached (incomplete)

* 4300 Inheritance and gift tax (Código do Imposto do Selo verba 1.2 (10 %; family exempt)): tried not read; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (Adicional ao IMI (CIMI art. 135-A)): tried not read; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)

* **4200 not levied (cited)**: PwC Worldwide Tax Summaries, Portugal, Individual - Other taxes, accessed 2025-08-01 (archived copy): net wealth tax: none (PwC WWTS Individual - Other taxes, 2025-08-01 (archived copy))
-/

namespace PtGlobal.Wealth
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .wealth, why := "net wealth tax: none" }]

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  []


end PtGlobal.Wealth
