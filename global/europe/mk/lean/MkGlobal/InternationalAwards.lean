import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.InternationalAwards
open Lean TaxKernel TaxKernel.Global

private def readScope (g : CanonGlobal) (income : Income) (record : Json) : Except String Unit := do
  let amount ← (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return ()
  if TaxKernel.K.«awardClass».str record != "unPopulationAward" ||
      TaxKernel.K.«awardingBody».str record != "unPopulationAwardCommittee" then
    throw "a covered award and its awarding institution are not established"
  if TaxKernel.K.«recipientClass».str record != "individual" ||
      (TaxKernel.K.«person».propVal record).any (fun value => value.getNat?.toOption != some income.person) then
    throw "an individual award recipient is not established"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[income.person]? | throw "individual recipient is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true then
    throw "resident individual recipient is not established"
  if TaxKernel.K.«awardDecision».readFlag record != .flag true || readKey record TaxKernel.K.«received».name readBoolVal != .flag true then
    throw "award decision and actual payment are not established"
  if TaxKernel.K.«compensationForServices».readFlag record != .flag false ||
      TaxKernel.K.«includedInPayroll».readFlag record != .flag false then
    throw "the award is not distinguished from remuneration for work"
  if TaxKernel.K.«amountBasis».str record != "gross" || TaxKernel.K.«currency».str record != "MKD" then
    throw "gross monetary award in denars is not established"
  if (TaxKernel.K.«withheld».propVal record).any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "payment date must be in the rule year"

private def notes (g : CanonGlobal) : List String :=
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.filterMap fun ((income, record), index) =>
      if TaxKernel.K.«kind».str record != "internationalOrganizationAward" then none else
        match readScope g income record with
        | .ok _ => none
        | .error why => some s!"MK international organization award {index + 1}: {why}; personal income tax treatment not computed"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.InternationalAwards
