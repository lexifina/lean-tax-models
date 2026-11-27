import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.OccasionalServices
open Lean TaxKernel TaxKernel.Global

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  let serviceClass := strField record "serviceClass"
  if income.kind != .services ||
      !(["occasionalContract", "registeredSeasonalEngagement"].contains serviceClass) then return none
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return none
  if serviceClass == "registeredSeasonalEngagement" then
    throw "registered seasonal engagement is not computed by this rule"
  if (propVal record "amountBasis").isSome && strField record "amountBasis" != "gross" then
    throw "a gross contractual fee is not established"
  if readKey record "includedInPayroll" readBoolVal != .flag false then
    throw "a payment separate from payroll is not established"
  match readKey record "article20Business" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "business receipts are not computed by this rule"
  match readKey record "statutoryExemption" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "the identified exemption requires a separate assessment"
  let route ← match strField record "payer" with
    | "company" => pure "80 point 1, 84, 92"
    | "individual" => pure "87(1) point 6, 88(1) point 7, 93(1)"
    | _ => throw "a company or direct individual payer is not established"
  if readKey record "payerResident" readBoolVal != .flag true then throw "a domestic payer is not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign service income and credits are not computed"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true then throw "individual residence is not established"
  if (propVal record "date").isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "payment date must be in the rule year"
  if amount % 10 != 0 then throw "fractional denar advance is not computed"
  return some (charge .pit "Personal income tax advance on occasional services" (Int.ofNat amount)
    id (fun basis => basis / 10) (event := s!"income {index}")
    (statute := s!"PIT Act arts. 11(1), 14, 15(1) point 16, 16(1) point 5, 17, {route}"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.map fun ((income, record), index) => assessment g income record (index + 1)

private def family : Family :=
  { name := "MK occasional services advance", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).zipIdx.filterMap (fun (result, index) =>
    match result with
    | .ok _ => none
    | .error why => some s!"MK service receipt {index + 1}: {why}; advance not computed for this receipt")

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.OccasionalServices
