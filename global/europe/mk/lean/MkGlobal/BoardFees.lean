import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.BoardFees
open Lean TaxKernel TaxKernel.Global

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  if TaxKernel.K.«kind».str record != "boardCompensation" then return none
  let amount ← (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return none
  if (TaxKernel.K.«amountBasis».propVal record).isSome && TaxKernel.K.«amountBasis».str record != "gross" then
    throw "a gross board fee is not established"
  if TaxKernel.K.«includedInPayroll».readFlag record != .flag false then
    throw "a payment separate from payroll is not established"
  if TaxKernel.K.«payer».str record != "company" || TaxKernel.K.«payerResident».readFlag record != .flag true then
    throw "a domestic company payer is not established"
  match TaxKernel.K.«foreign».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "foreign board fees and credits are not computed"
  if (TaxKernel.K.«withheld».propVal record).any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if (TaxKernel.K.«person».propVal record).any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[income.person]? | throw "individual recipient is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true then throw "individual residence is not established"
  if (TaxKernel.K.«date».propVal record).isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "payment date must be in the rule year"
  match TaxKernel.K.«role».str record with
  | "supervisoryMember" => pure ()
  | "executiveDirector" | "managementBoardMember" | "managingDirector" =>
    let employment := TaxKernel.K.«insuredByEmployment».readFlag record
    let selfEmployment := TaxKernel.K.«insuredBySelfEmployment».readFlag record
    match employment, selfEmployment with
    | .flag false, .flag false => throw "contributions for the uninsured executive are not computed"
    | .flag true, .absent | .flag true, .flag _ | .absent, .flag true | .flag false, .flag true => pure ()
    | _, _ => throw "employment or self-employment insurance is not established"
  | _ => throw "membership of a management or supervisory body is not established"
  if amount % 10 != 0 then throw "fractional denar advance is not computed"
  return some (charge .pit "Personal income tax advance on board remuneration" (Int.ofNat amount)
    id (fun basis => basis / 10) (event := s!"income {index}")
    (statute := "PIT Act arts. 11(1), 15 point 4, 16(1) point 5, 17, 80(1) point 1, 84, 92"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.map fun ((income, record), index) => assessment g income record (index + 1)

private def family : Family :=
  { name := "MK board remuneration advance", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).zipIdx.filterMap fun (result, index) =>
    match result with
    | .ok _ => none
    | .error why => some s!"MK board receipt {index + 1}: {why}; advance not computed for this receipt"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.BoardFees
