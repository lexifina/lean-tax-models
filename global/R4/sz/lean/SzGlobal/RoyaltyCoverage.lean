import SzGlobal.Y2026.Model

namespace SzGlobal.RoyaltyCoverage
open TaxKernel TaxKernel.Global

private def yearModel (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args entity => model.unsupported args entity ++
      (if entity.entity == .household && entity.incomes.any (fun income => income.kind == .royalty && income.amount != 0) then
        ["1100 Income tax on separate household royalty records is not modelled (incomplete)"]
       else []) }

def dated (model : DatedModel) : DatedModel :=
  { model with base := yearModel model.base, years := model.years.map yearModel }

end SzGlobal.RoyaltyCoverage
