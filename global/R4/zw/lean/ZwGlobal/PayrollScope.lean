import ZwGlobal.Social
import TaxKernel.Global2.MultiYear

namespace ZwGlobal.PayrollScope
open TaxKernel.Global

private def payrollNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || g.household.adults.any (·.wages > 0) then
    ["NSSA contributions: not modelled (worker-level monthly insurable earnings, applicable rates and currency needed)",
     "ZIMDEF levy: not modelled (applicable employer, taxable wage bill and currency needed)"]
  else []

private def withPayrollScope (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g =>
    (model.unsupported args g).filter (fun note => !(ZwGlobal.socialNotes g).contains note) ++ payrollNotes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withPayrollScope model.base, years := model.years.map withPayrollScope }

end ZwGlobal.PayrollScope
