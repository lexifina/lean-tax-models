import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.InternationalAwards
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  if strField record "awardClass" != "unPopulationAward" ||
      strField record "awardingBody" != "unPopulationAwardCommittee" then
    throw "a covered award and its awarding institution are not established"
  if strField record "recipientClass" != "individual" ||
      (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "an individual award recipient is not established"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true then
    throw "resident individual recipient is not established"
  if readKey record "awardDecision" readBoolVal != .flag true || readKey record "received" readBoolVal != .flag true then
    throw "award decision and actual payment are not established"
  if readKey record "compensationForServices" readBoolVal != .flag false ||
      readKey record "includedInPayroll" readBoolVal != .flag false then
    throw "the award is not distinguished from remuneration for work"
  if strField record "amountBasis" != "gross" || strField record "currency" != "MKD" then
    throw "gross monetary award in denars is not established"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "payment date must be in the rule year"

private def notes (g : CanonGlobal) : List String :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if strField record "kind" != "internationalOrganizationAward" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK international organization award {index + 1}: {why}; personal income tax treatment not computed"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.InternationalAwards
