import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.MedicalAssistance
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  if TaxKernel.K.«assistanceClass».str record != "treatmentAid" then
    throw "the payment is not identified as financial assistance for treatment"
  if (TaxKernel.K.«person».propVal record).any (fun value => value.getNat?.toOption != some income.person) then
    throw "beneficiary index must be a nonnegative integer"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[income.person]? | throw "individual beneficiary is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true then
    throw "resident individual beneficiary is not established"
  if TaxKernel.K.«includedInPayroll».readFlag record != .flag false || TaxKernel.K.«amountBasis».str record != "gross" then
    throw "gross assistance separate from payroll is not established"
  if (TaxKernel.K.«withheld».propVal record).any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "payment date must be in the rule year"
  if TaxKernel.K.«usedForTreatment».readFlag record != .flag true || (TaxKernel.K.«treatmentCountry».str record).isEmpty then
    throw "attribution to identified treatment is not established"
  if TaxKernel.K.«medicalRecord».readFlag record != .flag true then
    throw "medical documentation for the treatment is not established"
  if TaxKernel.K.«providerCostDocument».readFlag record != .flag true ||
      ((TaxKernel.K.«providerCostDocumentType».propVal record).isSome &&
        !(["invoice", "proForma"].contains (TaxKernel.K.«providerCostDocumentType».str record))) then
    throw "a treating institution's invoice or pro forma is not established"
  let category := TaxKernel.K.«expenseClass».str record
  if ["necessaryTransport", "necessaryLodging", "necessaryTravelAndLodging"].contains category then
    if TaxKernel.K.«necessaryForTreatment».readFlag record != .flag true ||
        TaxKernel.K.«documentedTravelAndLodging».readFlag record != .flag true then
      throw "documented transport or lodging necessary for the treatment is not established"
  else if category != "treatment" then
    throw "the payment is not allocated to a covered treatment expense category"
  let available ← (record.getObjVal? TaxKernel.K.«availableDocumentedCost».name >>= Json.getNat?).mapError
    (fun _ => "the documented cost attributable to this payment is not quantified")
  if available < amount then
    throw "the full payment exceeds the documented cost attributable to it"

private def notes (g : CanonGlobal) : List String :=
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if TaxKernel.K.«kind».str record != "medicalAssistance" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK medical assistance {index + 1}: {why}; personal income tax treatment not computed"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.MedicalAssistance
