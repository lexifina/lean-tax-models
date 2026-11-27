import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.AthleteReceipts
open Lean TaxKernel TaxKernel.Global

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  if strField record "kind" != "athleteCompensation" then return none
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return none
  let paymentClass := strField record "paymentClass"
  if paymentClass == "clubTransferIntermediary" ||
      ((propVal record "payee").isSome && strField record "payee" != "athlete") then
    throw "a direct payment to the individual athlete is not established"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  if readKey adult "resident" readBoolVal != .flag true then throw "individual residence is not established"
  if (propVal record "date").isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "payment date must be in the rule year"
  let competition := readKey record "officialInternationalCompetition" readBoolVal
  if paymentClass == "resultAward" then
    if competition != .flag true then throw "an award for an official international result is not established"
    return none
  if paymentClass == "officialTravelReimbursement" then
    if competition != .flag true || !(["nationalTeam", "sportsClub"].contains (strField record "participant")) then
      throw "qualifying official international team or club travel is not established"
    if !(["transport", "accommodation", "meals"].contains (strField record "travelCategory")) then
      throw "a qualifying travel expense component is not established"
    return none
  if paymentClass == "statutoryEliteBenefit" then throw "the statutory athlete benefit and contributions are not computed"
  if !(["professionalBonus", "professionalTransfer"].contains paymentClass) then
    throw "a professional athlete receipt is not established"
  match competition with
  | .absent | .flag false => pure ()
  | _ => throw "professional remuneration is not distinguished from an official result award"
  if strField record "amountBasis" != "gross" then throw "gross professional remuneration is not established"
  if readKey record "includedInPayroll" readBoolVal != .flag false then
    throw "a payment separate from payroll is not established"
  match readKey record "employmentPay" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "employment pay is not computed by this rule"
  if strField record "payer" != "sportsClub" || readKey record "payerResident" readBoolVal != .flag true then
    throw "a domestic sports club payer is not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign professional receipts and credits are not computed"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if amount % 10 != 0 then throw "fractional denar advance is not computed"
  return some (charge .pit "Personal income tax advance on professional athlete remuneration" (Int.ofNat amount)
    id (fun basis => basis / 10) (event := s!"income {index}")
    (statute := "PIT Act arts. 11(1), 15(1) point 6, 16(1) point 5, 17, 80(1) point 1, 84, 92"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.map fun ((income, record), index) => assessment g income record (index + 1)

private def family : Family :=
  { name := "MK professional athlete remuneration advance", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).zipIdx.filterMap fun (result, index) =>
    match result with
    | .ok _ => none
    | .error why => some s!"MK athlete receipt {index + 1}: {why}; advance not computed for this receipt"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.AthleteReceipts
