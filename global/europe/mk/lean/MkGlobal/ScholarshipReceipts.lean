import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.ScholarshipReceipts
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  if (TaxKernel.K.«person».propVal record).any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[income.person]? | throw "individual recipient is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true || TaxKernel.K.«payerResident».readFlag record != .flag true then
    throw "domestic recipient and payer status are not established"
  match TaxKernel.K.«foreign».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "foreign awards and credits are not computed"
  if TaxKernel.K.«includedInPayroll».readFlag record != .flag false || TaxKernel.K.«amountBasis».str record != "gross" then
    throw "a gross education award separate from payroll is not established"
  if (TaxKernel.K.«withheld».propVal record).any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "payment date must be in the rule year"
  let payer := TaxKernel.K.«payer».str record
  match TaxKernel.K.«awardClass».str record with
  | "pupilScholarship" | "studentScholarship" =>
    if ["stateAuthority", "educationMinistry"].contains payer then
      if TaxKernel.K.«statutoryAward».readFlag record != .flag true then
        throw "a state administration award made under law is not established"
    else if payer == "foundation" then
      if TaxKernel.K.«documentedAward».readFlag record != .flag true then
        throw "a foundation scholarship supported by credible documentation is not established"
    else throw "a qualifying state administration body or foundation is not established"
  | "pupilCompetitionAward" | "studentCompetitionAward" =>
    if TaxKernel.K.«educationSystemCompetition».readFlag record != .flag true then
      throw "a prize won in a competition within the education system is not established"
    if !(["educationMinistry", "primarySchool", "secondarySchool", "higherEducationInstitution"].contains payer) then
      throw "a qualifying ministry or educational institution is not established"
  | _ => throw "a pupil or student scholarship or competition prize is not established"

private def notes (g : CanonGlobal) : List String :=
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if TaxKernel.K.«kind».str record != "educationAward" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK education award {index + 1}: {why}; personal income tax treatment not computed"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.ScholarshipReceipts
