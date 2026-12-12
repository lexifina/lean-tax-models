import ZwGlobal.Other
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ZwGlobal.Stamp
open TaxKernel TaxKernel.Global

private def startedHundreds (value : Int) : Int :=
  if value > 0 then divR .up value 100 * 100 else value

private def withRegistrationRules (family : Family) : Family :=
  { family with run := fun args input prior =>
      let records := TaxKernel.K.«purchases».arr input.raw
      let ordinary := input.purchases.zipIdx.map fun (purchase, index) =>
        let record := records[index]?.getD Lean.Json.null
        if ((record.getObjVal? TaxKernel.K.«transactionTaxExempt».name >>= Lean.Json.getBool?).toOption.getD false) then
          { purchase with kind := .other }
        else purchase
      let purchases := ordinary.map fun purchase =>
        { purchase with price := startedHundreds purchase.price, assessed := startedHundreds purchase.assessed }
      let original := family.run args { input with purchases := ordinary } prior
      if original.isEmpty then [] else
      let adjusted := family.run args { input with purchases } prior
      original.zipWith (fun before after =>
        { before with gross := after.gross, credit := after.credit, due := after.due }) adjusted }

private def withStamp (model : GlobalModel) : GlobalModel :=
  { model with families := model.families.map fun family =>
      if family.name == ZwGlobal.stampImmovable.name then withRegistrationRules family else family }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withStamp model.base, years := model.years.map withStamp }

end ZwGlobal.Stamp
