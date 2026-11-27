import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.StateAwards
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
    throw "a gross award separate from payroll is not established"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "payment date must be in the rule year"
  match strField record "awardClass" with
  | "nationalArtistCompensation" => throw "tax treatment of a continuing national artist payment is not established"
  | "lifetimeAchievement" =>
    if !(["science", "culture", "sport"].contains (strField record "field")) then
      throw "a lifetime achievement in science, culture or sport is not established"
    if readKey record "awardDecision" readBoolVal != .flag true then
      throw "an individual lifetime achievement award decision is not established"
  | _ => throw "a statutory lifetime achievement award is not established"

private def notes (g : CanonGlobal) : List String :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if strField record "kind" != "publicAward" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK public award {index + 1}: {why}; personal income tax treatment not computed"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.StateAwards
