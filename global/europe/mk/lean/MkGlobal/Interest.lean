import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.Interest
open Lean TaxKernel TaxKernel.Global

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  if income.kind != .interest then return none
  let some instrument := propVal record "interestClass" | return none
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError (fun _ =>
    "assessed interest must be nonnegative whole denars")
  if amount == 0 then return none
  let kind ← instrument.getStr?.mapError (fun _ => "interest instrument must be a recognised string")
  if ["sightDeposit", "transactionAccount", "termDeposit", "mkStateBond", "mkMunicipalBond",
      "mkPublicLoan"].contains kind then return none
  if !(["loan", "privateBond"].contains kind) then throw "interest instrument is not classified"
  if g.household.interest != 0 then throw "the receipt may already be included in aggregate household interest"
  if readKey record "payerResident" readBoolVal != .flag true then throw "a domestic payer is not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign interest and credits are not computed"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let adults := arrField g.household.raw "adults"
  let some adult := adults[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true then throw "individual residence is not established"
  if (propVal record "date").isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "receipt date must be in the rule year"
  if amount % 10 != 0 then throw "fractional denar settlement is not computed"
  return some (charge .pit "Personal income tax on interest" (Int.ofNat amount) id
    (fun basis => basis / 10) (event := s!"income {index}")
    (statute := if kind == "loan" then "PIT Act arts. 11(1), 55(2), 56, 57(2)" else
                                      "PIT Act arts. 11(1), 55(4), 56, 57(2)"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.map fun ((income, record), index) => assessment g income record (index + 1)

private def family : Family :=
  { name := "MK individual interest receipts", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).zipIdx.filterMap (fun (result, index) =>
    match result with
    | .ok _ => none
    | .error why => some s!"MK interest receipt {index + 1}: {why}; tax not computed for this receipt")

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.Interest
