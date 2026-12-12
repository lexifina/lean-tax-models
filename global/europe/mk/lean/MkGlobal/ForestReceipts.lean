import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.ForestReceipts
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).mapError
    (fun _ => "gross receipt must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  let product := TaxKernel.K.«product».str record
  if product == "mushrooms" then throw "tax classification of gathered mushrooms is not computed"
  if !(["medicinalHerbs", "forestFruits"].contains product) then
    throw "a gathered medicinal herb or forest fruit is not established"
  if TaxKernel.K.«gatheredBySeller».readFlag record != .flag true then
    throw "gathering by the individual seller is not established"
  match TaxKernel.K.«processed».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "processed forest products are not computed by this rule"
  match TaxKernel.K.«article20Business».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "forest-product business receipts are not computed by this rule"
  match TaxKernel.K.«foreign».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "foreign forest receipts are not computed by this rule"
  if (TaxKernel.K.«person».propVal record).any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[income.person]? | throw "individual recipient is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true then throw "individual residence is not established"
  if (TaxKernel.K.«date».propVal record).isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "receipt date must be in the rule year"

private def notes (g : CanonGlobal) : List String :=
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if TaxKernel.K.«kind».str record != "gatheredForestProduct" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK forest receipt {index + 1}: {why}; tax not computed for this receipt"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.ForestReceipts
