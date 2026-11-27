import TgGlobal.Other
import TaxKernel.Global2.MultiYear

namespace TgGlobal.VehicleScope
open TaxKernel TaxKernel.Global Lean

def vehicleKind (company : Bool) (record : Json) : String :=
  strField record "vehicleKind" (if company then strField record "kind" "car" else "car")

def passenger (kind : String) : Bool := ["car", "bus"].contains kind

def vehicleAsset (record : Json) : Bool := strField record "kind" == "vehicle"

def passengerInput (canon : CanonGlobal) : CanonGlobal :=
  let company := canon.entity == .company
  let selected := passenger ∘ vehicleKind company
  let raw := if company then
    let companyRecord := R4.companyJson canon
    let records := R4.arrOf companyRecord "vehicles"
    if records.all selected then canon.raw else
      canon.raw.setObjVal! "company" (companyRecord.setObjVal! "vehicles" (.arr (records.filter selected).toArray))
  else
    let records := R4.arrOf canon.raw "assets"
    let keep := fun record => !vehicleAsset record || selected record
    if records.all keep then canon.raw else
      canon.raw.setObjVal! "assets" (.arr (records.filter keep).toArray)
  { canon with raw }

def scopeNotes (canon : CanonGlobal) : List String :=
  let company := canon.entity == .company
  let records := if company then R4.arrOf (R4.companyJson canon) "vehicles"
    else R4.arrOf canon.raw "assets"
  records.zipIdx.filterMap fun (record, index) =>
    if !company && !vehicleAsset record then none else
    let kind := vehicleKind company record
    if passenger kind || ["boat", "aircraft"].contains kind then none else
      let source := if company then "company vehicle" else "asset"
      some s!"CGI arts. 155–162 TVM: {source} {index + 1}: vehicle class outside the modelled passenger tariff"

def passengerFamily (family : Family) : Family :=
  if family.name == TgGlobal.tvm.name then
    { family with run := fun args canon prior => family.run args (passengerInput canon) prior }
  else family

def wrapModel (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map passengerFamily
    unsupported := fun args canon => model.unsupported args canon ++ scopeNotes canon }

def wrap (dated : DatedModel) : DatedModel :=
  { dated with base := wrapModel dated.base, years := dated.years.map wrapModel }

end TgGlobal.VehicleScope
