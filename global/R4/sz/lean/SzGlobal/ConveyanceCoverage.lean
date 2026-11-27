import SzGlobal.Y2026.Model

namespace SzGlobal.ConveyanceCoverage
open Lean TaxKernel TaxKernel.Global

private def readTransfers (entity : CanonGlobal) : List Transfer :=
  if entity.entity == .company && !(entity.raw.getObjVal? "household").isOk then
    (arrField entity.raw "transfers").toList.map parseTransfer
  else entity.transfers

private def leaseNotes (entity : CanonGlobal) : List String :=
  if (arrField entity.raw "documents").any (fun document => strField document "kind" == "lease") then
    ["4400 Duty on lease instruments is not modelled (incomplete)"]
  else []

private def yearModel (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args entity => model.unsupported args entity ++
      (if (readTransfers entity).any (fun transfer => transfer.kind == .gift && transfer.homeValue > 0) then
        ["4400 Transfer duty on gifted fixed property is not modelled from gift records (incomplete)"]
       else []) ++ leaseNotes entity }

def dated (model : DatedModel) : DatedModel :=
  { model with base := yearModel model.base, years := model.years.map yearModel }

end SzGlobal.ConveyanceCoverage
