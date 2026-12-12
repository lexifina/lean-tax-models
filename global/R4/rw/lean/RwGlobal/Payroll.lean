import TaxKernel.Global2
import TaxKernel.Keys

namespace RwGlobal.Payroll
open TaxKernel TaxKernel.Global Lean

private def historicalComparison (entity : CanonGlobal) : Bool :=
  entity.entity == .household && (entity.raw.getObjVal? TaxKernel.K.«household».name).isOk &&
    entity.household.bool? "w5Contrib" == some false

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    route := fun entity =>
      let household := model.route entity
      if historicalComparison entity then
        { household with raw := household.raw.setObjVal! TaxKernel.K.«w5Contrib».name (.bool true) }
      else household
    unsupported := fun args entity => model.unsupported args entity ++
      (if historicalComparison entity then
        ["w5Contrib=false is a legacy comparison setting, not an exemption from employee maternity or community health contributions. Use the legacy household interface for that comparison."]
       else []) }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end RwGlobal.Payroll
