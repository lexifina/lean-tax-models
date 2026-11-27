import SzGlobal.Y2026.Model
import TaxKernel.Global2.Property

namespace SzGlobal.MunicipalCoverage
open TaxKernel TaxKernel.Global

private def hasPositivePropertyEvidence (entity : CanonGlobal) : Bool :=
  entity.assets.any (fun asset => asset.kind.isRealEstate &&
    (asset.value > 0 || asset.assessed > 0 || asset.annualValue > 0)) ||
  [PropNum.marketValue, .assessedValue, .cadastralValue, .rentalValue, .landArea, .builtArea].any (fun field =>
    match readPropNum entity.raw field with
    | .num amount => amount > 0
    | _ => false)

private def yearModel (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args entity => model.unsupported args entity ++
      (if hasPositivePropertyEvidence entity then
        ["4100 Municipal immovable-property rates not modelled; applicable local schedule and approved valuation roll not verified (incomplete)"]
       else []) }

def dated (model : DatedModel) : DatedModel :=
  { model with base := yearModel model.base, years := model.years.map yearModel }

end SzGlobal.MunicipalCoverage
