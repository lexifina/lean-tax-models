import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.RecoverableWaste
open Lean TaxKernel TaxKernel.Global

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  if strField record "kind" != "recoverableSolidWaste" then return none
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "gross payment must be stated in nonnegative whole denars")
  if amount == 0 then return none
  match readKey record "article71Classified" readBoolVal with
  | .absent | .flag true => pure ()
  | _ => throw "classification as recoverable solid waste is not established"
  match readKey record "article20Business" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "business receipts are not computed by this rule"
  match strField record "saleChannel" with
  | "bookkeepingBuyer" => pure ()
  | "individualBuyer" => throw "the direct individual buyer route is not computed"
  | _ => throw "a supported bookkeeping buyer is not established"
  if readKey record "buyerWastePermitCoversSale" readBoolVal != .flag true then
    throw "the buyer's waste permit for this purchase is not established"
  if readKey record "lawfullyAcquiredWaste" readBoolVal != .flag true then
    throw "the seller's lawful acquisition of this waste is not established"
  if readKey record "payerResident" readBoolVal != .flag true then throw "a domestic buyer is not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign waste income and credits are not computed"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true then throw "individual residence is not established"
  if (propVal record "date").isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "payment date must be in the rule year"
  if amount % 20 != 0 then throw "fractional denar basis or advance is not computed"
  return some (charge .pit "Personal income tax advance on recoverable solid waste" (Int.ofNat amount)
    (fun _ => Int.ofNat (amount / 2)) (fun basis => basis / 10)
    (event := s!"income {index}") (statute := "PIT Act arts. 11(1), 71(2), 72, 73(2), 80 point 9, 84"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.map fun ((income, record), index) => assessment g income record (index + 1)

private def family : Family :=
  { name := "MK recoverable solid waste advance", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).zipIdx.filterMap (fun (result, index) =>
    match result with
    | .ok _ => none
    | .error why => some s!"MK waste receipt {index + 1}: {why}; advance not computed for this receipt")

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.RecoverableWaste
