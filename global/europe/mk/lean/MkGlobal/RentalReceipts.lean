import MkGlobal.Residence
import TaxKernel.Global2

namespace MkGlobal.RentalReceipts
open Lean TaxKernel TaxKernel.Global

private def records (g : CanonGlobal) : List (Income × Json) :=
  let raw := (arrField g.raw "incomes").toList
  if g.entity != .household || !([2025, 2026].contains g.year) || raw.length != g.incomes.length then []
  else g.incomes.zip raw

private def special (income : Income) (record : Json) : Bool :=
  income.kind == .rent && ["furnishedLease", "sublease"].contains (strField record "rentClass")

private def routeIncome (model : GlobalModel) (g : CanonGlobal) : Canon :=
  let items := records g
  if items.any (fun (income, record) => special income record) then
    model.route { g with incomes := items.filterMap (fun (income, record) =>
      if special income record then none else some income) }
  else model.route g

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) : Except String Charge := do
  let amount ← (record.getObjVal? "amount" >>= Json.getNat?).mapError
    (fun _ => "gross receipt must be stated in nonnegative whole denars")
  if strField record "amountBasis" != "gross" || strField record "currency" != "MKD" then
    throw "gross receipt in denars is not established"
  if strField record "propertyCountry" != "MK" || readKey record "payerResident" readBoolVal != .flag true then
    throw "domestic property and payer are not established"
  match readKey record "foreign" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "foreign receipts and credits are not computed"
  if (propVal record "person").any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (arrField g.household.raw "adults")[income.person]? | throw "individual recipient is missing"
  if readKey adult "resident" readBoolVal != .flag true then throw "individual residence is not established"
  if readKey record "grossIncludesTenantCosts" readBoolVal != .flag true then
    throw "inclusion of all qualifying tenant-paid costs in gross is not established"
  if (propVal record "withheld").any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding or credits are not computed"
  match readKey record "adjustedAssessment" readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw "an adjusted assessment or a correction is not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "receipt date must be in the rule year"
  let payerArticle ← match readKey record "payerKeepsBooks" readBoolVal with
    | .flag true => pure "80(1) point 4, 84–85, 92"
    | .flag false =>
      if strField record "payer" == "individual" then pure "87(1) point 1, 88(1) points 1–2, 93"
      else throw "an individual non-bookkeeping payer is not established"
    | _ => throw "payer bookkeeping status is not established"
  let (basis, paragraph) ← if strField record "rentClass" == "furnishedLease" then do
      if !(["residential", "business"].contains (strField record "premisesUse")) then
        throw "furnished residential or business premises are not established"
      if (propVal record "upstreamRentPaid").isSome then throw "lease and sublease facts conflict"
      if amount * 85 % 100 != 0 then throw "fractional denar basis is not computed"
      pure (amount * 85 / 100, "2")
    else do
      let paid ← (record.getObjVal? "upstreamRentPaid" >>= Json.getNat?).mapError
        (fun _ => "actual upstream rent paid must be stated in nonnegative whole denars")
      if paid > amount then throw "upstream rent above gross is not computed"
      pure (amount - paid, "3")
  if basis % 10 != 0 then throw "fractional denar tax is not computed"
  return charge .pit "Personal income tax on rent" (Int.ofNat amount) (fun _ => Int.ofNat basis)
    (fun relieved => relieved / 10) (event := s!"income {index}")
    (statute := s!"PIT Act arts. 11(1), 51–52, 53({paragraph}), 53(4), {payerArticle}")

private def decisions (g : CanonGlobal) : List (Nat × Except String Charge) :=
  (records g).zipIdx.filterMap fun ((income, record), index) =>
    if special income record then some (index + 1, assessment g income record (index + 1)) else none

private def family : Family :=
  { name := "MK furnished lease and sublease income", covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun (_, result) => result.toOption) }

private def notes (g : CanonGlobal) : List String :=
  (decisions g).filterMap fun (index, result) =>
    match result with
    | .ok _ => none
    | .error why => some s!"MK rent receipt {index}: {why}; rent tax not computed for this receipt"

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    route := routeIncome model
    families := model.families ++ [family]
    unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.RentalReceipts
