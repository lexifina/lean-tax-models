import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.CourtFees
open Lean TaxKernel TaxKernel.Global

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  if strField record "kind" != "courtCompensation" then return none
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if amount == 0 then return none
  match strField record "role" with
  | "layJudge" => pure ()
  | "courtExpert" => throw "court expert remuneration is not computed by this rule"
  | "insolvencyTrustee" => throw "insolvency trustee remuneration is not computed by this rule"
  | _ => throw "a lay judge appointment is not established"
  if strField record "amountBasis" != "gross" then throw "gross court remuneration is not established"
  if readKey record "employedByRelevantInstitution" readBoolVal != .flag false then
    throw "non-employee capacity at the relevant institution is not established"
  match readKey record "includesTravelReimbursement" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "travel reimbursement is not separated from remuneration"
  match readKey record "businessReceipt" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "business receipts are not computed by this rule"
  if strField record "payer" != "court" || readKey record "payerResident" readBoolVal != .flag true then
    throw "a domestic court payer is not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign court remuneration and credits are not computed"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true then throw "individual residence is not established"
  if (propVal record "date").isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "payment date must be in the rule year"
  if amount % 10 != 0 then throw "fractional denar advance is not computed"
  return some (charge .pit "Personal income tax advance on lay judge remuneration" (Int.ofNat amount)
    id (fun basis => basis / 10) (event := s!"income {index}")
    (statute := "PIT Act arts. 11(1), 15(1) point 11, 16(1) point 5, 17, 80(1) point 1, 84, 92"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.map fun ((income, record), index) => assessment g income record (index + 1)

private def family : Family :=
  { name := "MK lay judge remuneration advance", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).zipIdx.filterMap fun (result, index) =>
    match result with
    | .ok _ => none
    | .error why => some s!"MK court receipt {index + 1}: {why}; advance not computed for this receipt"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.CourtFees
