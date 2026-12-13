import ZwGlobal.Other
import TaxKernel.Global2.MultiYear

namespace ZwGlobal.VehicleLicence
open TaxKernel TaxKernel.Global

private def licenceTaxes : List VehicleTax :=
  ZwGlobal.zinaraTaxes.map fun rule => { rule with fxRate := none }

private def withLicence (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun current =>
      if !current.isFamily ZwGlobal.zinara then current else
      { current with run := fun args g prior =>
        if (fxInput? g TaxKernel.Global.Iso4217.USD).isSome then current.run args g prior else vehicleTaxCharges licenceTaxes g },
    unsupported := fun args g =>
      let previous := ZwGlobal.otherNotes g
      let current := vehicleTaxUnknown "Vehicle licence fees (ZINARA; annual, by vehicle mass, in US$)" licenceTaxes g
      let notes := model.unsupported args g
      if previous == current then notes else notes.filter (fun note => !previous.contains note) ++ current }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withLicence model.base, years := model.years.map withLicence }

end ZwGlobal.VehicleLicence
