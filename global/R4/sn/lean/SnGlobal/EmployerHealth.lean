import TaxKernel.Global

namespace SnGlobal.EmployerHealth
open TaxKernel.Global

def notes (g : CanonGlobal) : List String :=
  let hasPay := if g.entity == .company then decide (g.company.payroll > 0)
    else g.household.adults.any (·.wages > 0)
  if hasPay then
    ["2200 employer health insurance (IPM): not computed. CSS and IPRES amounts exclude employer health contributions; the applicable scheme and contribution terms are needed."]
  else []

end SnGlobal.EmployerHealth
