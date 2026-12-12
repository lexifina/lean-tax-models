import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.RightsIncome
open Lean TaxKernel TaxKernel.Global

private def wholeDenars (record : Json) (key : String) : Except String Nat :=
  (record.getObjVal? key >>= Json.getNat?).mapError (fun _ => s!"{key} must be stated in nonnegative whole denars")

private def originalWorkExpenses (record : Json) : Except String Nat :=
  match TaxKernel.K.«workClass».str record with
  | "sculpture" => pure 50
  | "musicalWork" => pure 40
  | "scientificWork" => pure 30
  | "translation" => pure 20
  | _ => throw "the original work is not classified in a supported statutory expense group"

private def taxableBasis (record : Json) (amount : Nat) : Except String (Nat × String) := do
  let capacity := TaxKernel.K.«rightsCapacity».str record
  if !(["original", "heir", "transferee"].contains capacity) then
    throw "original ownership or a qualifying transfer must be identified"
  let copyright := TaxKernel.K.«rightsClass».str record == "copyright"
  if !copyright && (TaxKernel.K.«rightsClass».str record != "industrialProperty" ||
      TaxKernel.K.«rightType».str record != "patent") then
    throw "only qualifying copyright and patent consideration is computed"
  if capacity == "original" then
    if (TaxKernel.K.«paidAgentFeesMkd».propVal record).isSome then
      throw "paid agency fees are not combined with standard original-right expenses"
    let expense ← if copyright then originalWorkExpenses record else pure 10
    let numerator := amount * (100 - expense)
    if numerator % 100 != 0 then throw "fractional denar basis is not computed"
    return (numerator / 100, if copyright then "38, 39, 40(1), 80 point 2" else "48, 49, 50(1), 80 point 5")
  if copyright then
    let fees ← wholeDenars record "paidAgentFeesMkd"
    if fees > amount then throw "qualifying paid agency fees exceed the separate receipt"
    return (amount - fees, "38, 39, 41, 80 point 2")
  if (TaxKernel.K.«paidAgentFeesMkd».propVal record).isSome then
    throw "agency fees are not deducted from transferred patent consideration"
  return (amount, "48, 49, 50(2), 80 point 5")

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) :
    Except String (Option Charge) := do
  if income.kind != .royalty || (TaxKernel.K.«rightsClass».propVal record).isNone then return none
  let amount ← wholeDenars record "amount"
  if amount == 0 then return none
  if TaxKernel.K.«payerResident».readFlag record != .flag true then throw "a domestic payer is not established"
  match TaxKernel.K.«foreign».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "foreign rights income and credits are not computed"
  match TaxKernel.K.«includedInPayroll».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "a payment separate from payroll is not established"
  if (TaxKernel.K.«withheld».propVal record).any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  if (TaxKernel.K.«person».propVal record).any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[income.person]? | throw "individual recipient is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true then throw "individual residence is not established"
  if (TaxKernel.K.«date».propVal record).isSome then
    let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
    if year != g.year then throw "payment date must be in the rule year"
  let (basis, articles) ← taxableBasis record amount
  if basis == 0 then return none
  if basis % 10 != 0 then throw "fractional denar settlement is not computed"
  let name := if TaxKernel.K.«rightsClass».str record == "copyright" then "copyright" else "patent rights"
  return some (charge .pit s!"Personal income tax on {name}" (Int.ofNat amount) (fun _ => Int.ofNat basis)
    (fun taxable => taxable / 10) (event := s!"income {index}") (statute := s!"PIT Act arts. 11(1), {articles}, 84"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then [] else
    (g.incomes.zip records).zipIdx.map fun ((income, record), index) => assessment g income record (index + 1)

private def family : Family :=
  { name := "MK domestic rights income", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).zipIdx.filterMap (fun (result, index) =>
    match result with
    | .ok _ => none
    | .error why => some s!"MK rights receipt {index + 1}: {why}; tax not computed for this receipt")

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.RightsIncome
