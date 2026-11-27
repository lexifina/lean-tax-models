import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.VolunteerReceipts
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true || strField record "volunteerStatus" != "domestic" then
    throw "domestic resident volunteer status is not established"
  let age ← (adult.getObjVal? "age" >>= Json.getNat?).mapError (fun _ => "adult age is not established")
  if age < 18 then throw "minor volunteer conditions are not computed"
  if readKey record "payerResident" readBoolVal != .flag true ||
      !(["association", "foundation", "religiousBody", "publicInstitution", "stateAuthority", "municipality",
        "cityOfSkopje"].contains (strField record "payer")) then
    throw "a qualifying domestic organiser is not established"
  if readKey record "includedInPayroll" readBoolVal != .flag false || strField record "amountBasis" != "gross" then
    throw "a gross reimbursement separate from payroll is not established"
  if readKey record "agreedInContract" readBoolVal != .flag true ||
      readKey record "documentedExpenses" readBoolVal != .flag true then
    throw "an expense agreed in the volunteer contract and actually incurred is not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign reimbursements and credits are not computed"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "payment date must be in the rule year"
  let category := strField record "expenseClass"
  if ["food", "commute", "foodAndCommute"].contains category then
    throw "the indexed food and commuting reimbursement limit is not computed"
  if !(["officialTravel", "training"].contains category) then
    throw "a recognised volunteer expense category is not established"
  if (record.getObjVal? "employeeEquivalent" >>= Json.getNat?).toOption != some amount then
    throw "the same expense reimbursement amount as for the organiser's employees is not established"

private def notes (g : CanonGlobal) : List String :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if strField record "kind" != "volunteerPayment" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK volunteer receipt {index + 1}: {why}; personal income tax treatment not computed"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.VolunteerReceipts
