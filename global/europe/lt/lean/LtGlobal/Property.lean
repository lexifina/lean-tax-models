import LtGlobal.Pit

/-!
# LT 2025: Property family not reached (incomplete)

* 4400 Real-estate transfer and stamp duties (no real-estate transfer tax (notary fees): absence not yet cited): tried not read; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (Nekilnojamojo turto mokesčio įstatymas (Vilnius)): tried not read; would unlock: the act and the reference municipality's 2025 rate (registry choice)

* **4400 not levied (cited)**: PwC Worldwide Tax Summaries, Lithuania, Corporate - Other taxes, accessed 2025-05-25 (archived copy): stamp duty: none; state-service fees only (notary, registers) (PwC WWTS Corporate - Other taxes, 2025-05-25 (archived copy))
-/

namespace LtGlobal.Property
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .transactions, why := "stamp duty: none; state-service fees only (notary, registers)" }]

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4100 Recurrent property tax: not modelled (incomplete: not read)"] else [])


end LtGlobal.Property
