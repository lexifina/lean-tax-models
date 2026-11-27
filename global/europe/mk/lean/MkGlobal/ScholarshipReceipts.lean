import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.ScholarshipReceipts
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true || readKey record "payerResident" readBoolVal != .flag true then
    throw "domestic recipient and payer status are not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign awards and credits are not computed"
  if readKey record "includedInPayroll" readBoolVal != .flag false || strField record "amountBasis" != "gross" then
    throw "a gross education award separate from payroll is not established"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "payment date must be in the rule year"
  let payer := strField record "payer"
  match strField record "awardClass" with
  | "pupilScholarship" | "studentScholarship" =>
    if ["stateAuthority", "educationMinistry"].contains payer then
      if readKey record "statutoryAward" readBoolVal != .flag true then
        throw "a state administration award made under law is not established"
    else if payer == "foundation" then
      if readKey record "documentedAward" readBoolVal != .flag true then
        throw "a foundation scholarship supported by credible documentation is not established"
    else throw "a qualifying state administration body or foundation is not established"
  | "pupilCompetitionAward" | "studentCompetitionAward" =>
    if readKey record "educationSystemCompetition" readBoolVal != .flag true then
      throw "a prize won in a competition within the education system is not established"
    if !(["educationMinistry", "primarySchool", "secondarySchool", "higherEducationInstitution"].contains payer) then
      throw "a qualifying ministry or educational institution is not established"
  | _ => throw "a pupil or student scholarship or competition prize is not established"

private def notes (g : CanonGlobal) : List String :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if strField record "kind" != "educationAward" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK education award {index + 1}: {why}; personal income tax treatment not computed"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.ScholarshipReceipts
