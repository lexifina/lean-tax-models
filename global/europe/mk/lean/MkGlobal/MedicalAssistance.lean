import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.MedicalAssistance
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  if strField record "assistanceClass" != "treatmentAid" then
    throw "the payment is not identified as financial assistance for treatment"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "beneficiary index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual beneficiary is missing"
  if readKey adult "resident" readBoolVal != .flag true then
    throw "resident individual beneficiary is not established"
  if readKey record "includedInPayroll" readBoolVal != .flag false || strField record "amountBasis" != "gross" then
    throw "gross assistance separate from payroll is not established"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "payment date must be in the rule year"
  if readKey record "usedForTreatment" readBoolVal != .flag true || (strField record "treatmentCountry").isEmpty then
    throw "attribution to identified treatment is not established"
  if readKey record "medicalRecord" readBoolVal != .flag true then
    throw "medical documentation for the treatment is not established"
  if readKey record "providerCostDocument" readBoolVal != .flag true ||
      ((propVal record "providerCostDocumentType").isSome &&
        !(["invoice", "proForma"].contains (strField record "providerCostDocumentType"))) then
    throw "a treating institution's invoice or pro forma is not established"
  let category := strField record "expenseClass"
  if ["necessaryTransport", "necessaryLodging", "necessaryTravelAndLodging"].contains category then
    if readKey record "necessaryForTreatment" readBoolVal != .flag true ||
        readKey record "documentedTravelAndLodging" readBoolVal != .flag true then
      throw "documented transport or lodging necessary for the treatment is not established"
  else if category != "treatment" then
    throw "the payment is not allocated to a covered treatment expense category"
  let available ← (record.getObjVal? "availableDocumentedCost" >>= Json.getNat?).mapError
    (fun _ => "the documented cost attributable to this payment is not quantified")
  if available < amount then
    throw "the full payment exceeds the documented cost attributable to it"

private def notes (g : CanonGlobal) : List String :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if strField record "kind" != "medicalAssistance" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK medical assistance {index + 1}: {why}; personal income tax treatment not computed"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.MedicalAssistance
