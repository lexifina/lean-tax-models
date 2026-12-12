import ToGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ToGlobal.RoadVehicles
open TaxKernel TaxKernel.Global Lean

def roadKind (kind : String) : Bool := ["car", "motorcycle", "van", "truck", "bus"].contains kind

def notice (raw : Json) (kind source : String) : Option String :=
  if roadKind kind && !TaxKernel.K.«foreign».bool raw && ["", "TO"].contains (TaxKernel.K.«situs».str raw) &&
      ["", "TO"].contains (TaxKernel.K.«country».str raw) then
    some s!"Traffic Act ss 4–8, 21; Traffic Regulations regs 34–35, Fourth Schedule, {source}: road registration, examination and vehicle licence charges not computed. Holding a vehicle does not establish licensed use in Tonga, licence term or exemption."
  else none

def notes (input : CanonGlobal) : List String :=
  let assets := (TaxKernel.K.«assets».arr input.raw).toList.zipIdx.filterMap fun (asset, idx) =>
    if TaxKernel.K.«kind».str asset == "vehicle" then notice asset (TaxKernel.K.«vehicleKind».str asset) s!"asset {idx + 1}" else none
  let company := (input.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null
  let fleet := (TaxKernel.K.«vehicles».arr company).toList.zipIdx.filterMap fun (vehicle, idx) =>
    let kind := (vehicle.getObjValAs? String "vehicleKind").toOption.getD (TaxKernel.K.«kind».str vehicle)
    notice vehicle kind s!"company vehicle {idx + 1}"
  assets ++ (if input.entity == .company then fleet else [])

def withNotes (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args input => model.unsupported args input ++ notes input }

def dated (model : DatedModel) : DatedModel :=
  { base := withNotes model.base, years := model.years.map withNotes }

end ToGlobal.RoadVehicles
