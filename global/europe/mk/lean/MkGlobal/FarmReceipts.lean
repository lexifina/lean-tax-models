import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.FarmReceipts
open Lean TaxKernel TaxKernel.Global

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  if strField record "kind" != "agriculturalProduce" then return none
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "gross payment must be stated in nonnegative whole denars")
  if amount == 0 then return none
  if readKey record "ownProduction" readBoolVal != .flag true then
    throw "sale of the recipient's own production is not established"
  if readKey record "article20Business" readBoolVal != .flag false then
    throw "the receipt is not identified as outside Article 20 business income"
  let route ← match strField record "saleChannel" with
    | "bookkeepingBuyer" => pure "80 point 3, 84"
    | "individualOffMarket" => pure "87(1) point 5, 88(1) point 6"
    | "greenMarket" => throw "the green-market assessed net basis is not computed"
    | _ => throw "a supported domestic sale channel is not established"
  if readKey record "payerResident" readBoolVal != .flag true then throw "a domestic buyer is not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign produce income and credits are not computed"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true then throw "individual residence is not established"
  if (propVal record "date").isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "payment date must be in the rule year"
  if amount % 50 != 0 then throw "fractional denar basis or advance is not computed"
  return some (charge .pit "Personal income tax advance on own produce" (Int.ofNat amount)
    (fun _ => Int.ofNat (amount / 5)) (fun basis => basis / 10)
    (event := s!"income {index}") (statute := s!"PIT Act arts. 11(1), 42–44, {route}"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.map fun ((income, record), index) => assessment g income record (index + 1)

private def family : Family :=
  { name := "MK own-produce advance", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).zipIdx.filterMap (fun (result, index) =>
    match result with
    | .ok none => none
    | .ok (some _) => some s!"MK own-produce receipt {index + 1}: advance only; any later refund under PIT Act art. 46 is not included"
    | .error why => some s!"MK own-produce receipt {index + 1}: {why}; advance not computed for this receipt")

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.FarmReceipts
