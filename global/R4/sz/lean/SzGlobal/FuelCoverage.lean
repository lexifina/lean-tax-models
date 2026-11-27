import SzGlobal.Y2026.Model

namespace SzGlobal.FuelCoverage
open TaxKernel TaxKernel.Global

private def roadFuel (good : Good) : Bool :=
  good == .petrol || good == .diesel

private def yearModel (model : GlobalModel) (warnBasket : Bool) : GlobalModel :=
  { model with unsupported := fun args entity => model.unsupported args entity ++
      (if entity.company.sales.any (fun sale => roadFuel sale.good && sale.net > 0) ||
          (warnBasket && entity.consumption.any (fun line =>
            roadFuel line.good && (line.amount > 0 || line.quantity > 0))) then
        ["Fuel tax and petroleum levies not modelled; applicability, commencement and dated rates not verified (incomplete)"]
       else []) }

def dated (model : DatedModel) : DatedModel :=
  { model with base := yearModel model.base false, years := model.years.map (yearModel · true) }

end SzGlobal.FuelCoverage
