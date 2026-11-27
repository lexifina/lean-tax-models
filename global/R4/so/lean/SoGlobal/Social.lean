import R4Common

/-! # SO 2025: Social (P3-P7; generated from specs/pkgs/so.json)

No family modelled: the notes list what is not modelled and why. -/

namespace SoGlobal
open TaxKernel TaxKernel.Global


def socialNotes (g : CanonGlobal) : List String :=
  (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["2200 Employer social security contributions: not modelled (Law 20/2024 Arts. 4 and 12 cover eligible federal civil servants; 2025 and 2026 payroll implementation not verified)"] else [])

end SoGlobal
