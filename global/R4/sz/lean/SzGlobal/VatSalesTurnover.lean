import SzGlobal.Consumption
import TaxKernel.Keys

namespace SzGlobal.VatSalesTurnover
open Lean TaxKernel TaxKernel.Global

def missingTurnover (entity : CanonGlobal) : Bool :=
  match entity.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok company => match company.getObjVal? TaxKernel.K.«turnover».name with
    | .ok .null => true
    | .ok _ => false
    | .error _ => true
  | .error _ => false

def withSalesTurnover (entity : CanonGlobal) : CanonGlobal :=
  if entity.entity == .company && missingTurnover entity then
    let salesTurnover := isum (entity.company.sales.map (·.net))
    if salesTurnover > 0 then { entity with company := { entity.company with turnover := salesTurnover } }
    else entity
  else entity

def family (old : Family) : Family :=
  if old.name != SzGlobal.vat.name then old else
    { old with run := fun args entity previous => old.run args (withSalesTurnover entity) previous }

def scope (year : GlobalModel) : GlobalModel := { year with families := year.families.map family }

def dated (model : DatedModel) : DatedModel :=
  { model with base := scope model.base, years := model.years.map scope }

end SzGlobal.VatSalesTurnover
