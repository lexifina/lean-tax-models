import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.ForestReceipts
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "gross receipt must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  let product := strField record "product"
  if product == "mushrooms" then throw "tax classification of gathered mushrooms is not computed"
  if !(["medicinalHerbs", "forestFruits"].contains product) then
    throw "a gathered medicinal herb or forest fruit is not established"
  if readKey record "gatheredBySeller" readBoolVal != .flag true then
    throw "gathering by the individual seller is not established"
  match readKey record "processed" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "processed forest products are not computed by this rule"
  match readKey record "article20Business" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "forest-product business receipts are not computed by this rule"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign forest receipts are not computed by this rule"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true then throw "individual residence is not established"
  if (propVal record "date").isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "receipt date must be in the rule year"

private def notes (g : CanonGlobal) : List String :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if strField record "kind" != "gatheredForestProduct" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK forest receipt {index + 1}: {why}; tax not computed for this receipt"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.ForestReceipts
