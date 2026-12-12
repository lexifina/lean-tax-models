import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.VolunteerReceipts
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  if (TaxKernel.K.«person».propVal record).any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[income.person]? | throw "individual recipient is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true || TaxKernel.K.«volunteerStatus».str record != "domestic" then
    throw "domestic resident volunteer status is not established"
  let age ← (adult.getObjVal? TaxKernel.K.«age».name >>= Json.getNat?).mapError (fun _ => "adult age is not established")
  if age < 18 then throw "minor volunteer conditions are not computed"
  if TaxKernel.K.«payerResident».readFlag record != .flag true ||
      !(["association", "foundation", "religiousBody", "publicInstitution", "stateAuthority", "municipality",
        "cityOfSkopje"].contains (TaxKernel.K.«payer».str record)) then
    throw "a qualifying domestic organiser is not established"
  if TaxKernel.K.«includedInPayroll».readFlag record != .flag false || TaxKernel.K.«amountBasis».str record != "gross" then
    throw "a gross reimbursement separate from payroll is not established"
  if TaxKernel.K.«agreedInContract».readFlag record != .flag true ||
      readKey record TaxKernel.K.«documentedExpenses».name readBoolVal != .flag true then
    throw "an expense agreed in the volunteer contract and actually incurred is not established"
  match TaxKernel.K.«foreign».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "foreign reimbursements and credits are not computed"
  if (TaxKernel.K.«withheld».propVal record).any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "payment date must be in the rule year"
  let category := TaxKernel.K.«expenseClass».str record
  if ["food", "commute", "foodAndCommute"].contains category then
    throw "the indexed food and commuting reimbursement limit is not computed"
  if !(["officialTravel", "training"].contains category) then
    throw "a recognised volunteer expense category is not established"
  if (record.getObjVal? TaxKernel.K.«employeeEquivalent».name >>= Json.getNat?).toOption != some amount then
    throw "the same expense reimbursement amount as for the organiser's employees is not established"

private def notes (g : CanonGlobal) : List String :=
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if TaxKernel.K.«kind».str record != "volunteerPayment" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK volunteer receipt {index + 1}: {why}; personal income tax treatment not computed"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.VolunteerReceipts
