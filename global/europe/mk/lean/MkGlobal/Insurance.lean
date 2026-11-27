import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.Insurance
open Lean TaxKernel TaxKernel.Global

private def amountAt (record : Json) (key : String) : Except String Nat :=
  (record.getObjVal? key >>= Json.getNat?).mapError (fun _ => s!"{key} must be nonnegative whole denars")

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  if strField record "kind" != "insurance" then return none
  let amount ← amountAt record "amount"
  if amount == 0 then return none
  if strField record "insuranceClass" != "lifeMaturityPayout" then
    throw "only separately reported life insurance maturity payouts are computed"
  if readKey record "payerResident" readBoolVal != .flag true then throw "a domestic payer is not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign insurance income and credits are not computed"
  match readKey record "includedInPayroll" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "the payout is not established as separate from payroll"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true then throw "individual residence is not established"
  if (propVal record "date").isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "payment date must be in the rule year"
  let premiums ← match propVal record "individualPremiumsPaidMkd", propVal record "previouslyTaxedThirdPartyPremiumsMkd" with
    | some _, none => amountAt record "individualPremiumsPaidMkd"
    | none, some _ => amountAt record "previouslyTaxedThirdPartyPremiumsMkd"
    | _, _ => throw "one qualifying premium history for this payout is required; mixed histories are not computed"
  if premiums > amount then throw "a payout below qualifying premiums is not computed"
  let basis := amount - premiums
  if basis == 0 then return none
  if basis % 10 != 0 then throw "fractional denar settlement is not computed"
  return some (charge .pit "Personal income tax on life insurance maturity payout" (Int.ofNat amount)
    (fun _ => Int.ofNat basis) (fun taxable => taxable / 10) (event := s!"income {index}")
    (statute := "PIT Act arts. 11(1), 68 point 4, 69, 70 point 4, 80 point 8, 84"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.map fun ((income, record), index) => assessment g income record (index + 1)

private def family : Family :=
  { name := "MK insurance income", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).zipIdx.filterMap (fun (result, index) =>
    match result with
    | .ok _ => none
    | .error why => some s!"MK insurance receipt {index + 1}: {why}; tax not computed for this receipt")

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.Insurance
