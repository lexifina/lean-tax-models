import CnhkGlobal.Salaries

/-! # Hong Kong SAR: no 1.x PIT model (PLAN.md §2: a new entity). The PIT line is the salaries tax of the year of
assessment 2025/26 (key 2025), written in kernel 2.0 (`CnhkGlobal/Salaries.lean`; 2025 fix by builder W2, FINDINGS
CN-HK 2025-FIX-W2: the stub line before it computed nothing). The SAR's other taxes are families of this project. -/

namespace CnhkGlobal
open TaxKernel TaxKernel.Global Lean

def pitLine (args : List String) (c : HouseholdLine) : Json := Salaries.line Salaries.p25 args c

def base : GlobalModel :=
  { code := "CN-HK", name := "Hong Kong SAR", currency := "HKD", pit := pitLine, pitCharges := Salaries.charges }

/-- The salaries tax of a household (for stacking). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end CnhkGlobal
