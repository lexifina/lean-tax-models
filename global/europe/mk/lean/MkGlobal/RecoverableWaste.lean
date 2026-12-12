import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.RecoverableWaste
open Lean TaxKernel TaxKernel.Global

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  if TaxKernel.K.«kind».str record != "recoverableSolidWaste" then return none
  let amount ← (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).mapError
    (fun _ => "gross payment must be stated in nonnegative whole denars")
  if amount == 0 then return none
  match TaxKernel.K.«article71Classified».readFlag record with
  | .absent | .flag true => pure ()
  | _ => throw "classification as recoverable solid waste is not established"
  match TaxKernel.K.«article20Business».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "business receipts are not computed by this rule"
  match TaxKernel.K.«saleChannel».str record with
  | "bookkeepingBuyer" => pure ()
  | "individualBuyer" => throw "the direct individual buyer route is not computed"
  | _ => throw "a supported bookkeeping buyer is not established"
  if TaxKernel.K.«buyerWastePermitCoversSale».readFlag record != .flag true then
    throw "the buyer's waste permit for this purchase is not established"
  if TaxKernel.K.«lawfullyAcquiredWaste».readFlag record != .flag true then
    throw "the seller's lawful acquisition of this waste is not established"
  if TaxKernel.K.«payerResident».readFlag record != .flag true then throw "a domestic buyer is not established"
  match TaxKernel.K.«foreign».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "foreign waste income and credits are not computed"
  if (TaxKernel.K.«withheld».propVal record).any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if (TaxKernel.K.«person».propVal record).any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[income.person]? | throw "individual recipient is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true then throw "individual residence is not established"
  if (TaxKernel.K.«date».propVal record).isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "payment date must be in the rule year"
  if amount % 20 != 0 then throw "fractional denar basis or advance is not computed"
  return some (charge .pit "Personal income tax advance on recoverable solid waste" (Int.ofNat amount)
    (fun _ => Int.ofNat (amount / 2)) (fun basis => basis / 10)
    (event := s!"income {index}") (statute := "PIT Act arts. 11(1), 71(2), 72, 73(2), 80 point 9, 84"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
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
