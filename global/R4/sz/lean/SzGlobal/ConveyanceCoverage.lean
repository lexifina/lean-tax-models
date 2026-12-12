import SzGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SzGlobal.ConveyanceCoverage
open Lean TaxKernel TaxKernel.Global

private def readTransfers (entity : CanonGlobal) : List Transfer :=
  if entity.entity == .company && !(entity.raw.getObjVal? TaxKernel.K.«household».name).isOk then
    (TaxKernel.K.«transfers».arr entity.raw).toList.map parseTransfer
  else entity.transfers

private def leaseNotes (entity : CanonGlobal) : List String :=
  if (TaxKernel.K.«documents».arr entity.raw).any (fun document => TaxKernel.K.«kind».str document == "lease") then
    ["4400 Duty on lease instruments is not modelled (grade C)"]
  else []

private def yearModel (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args entity => model.unsupported args entity ++
      (if (readTransfers entity).any (fun transfer => transfer.kind == .gift && transfer.homeValue > 0) then
        ["4400 Transfer duty on gifted fixed property is not modelled from gift records (grade C)"]
       else []) ++ leaseNotes entity }

def dated (model : DatedModel) : DatedModel :=
  { model with base := yearModel model.base, years := model.years.map yearModel }

end SzGlobal.ConveyanceCoverage
