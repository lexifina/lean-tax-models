import R4Common

/-! # GW 2025: Social (P3-P7; generated from specs/pkgs/gw.json)

No family modelled: the notes list what is not modelled and why. -/

namespace GwGlobal
open TaxKernel TaxKernel.Global


def socialNotes (g : CanonGlobal) : List String :=
  (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["2200 INSS employer contributions: not modelled (Decreto-Lei n.º 5/86 regulation arts. 1-5 and 81-84 and the official INSS 2025 remuneration return are held and read; current remuneration and exception handling, monthly rounding and allocation, the separate occupational-risk tariff, and the 2026 amendment chain remain unresolved)"] else [])

end GwGlobal
