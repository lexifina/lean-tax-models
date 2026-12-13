import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.RentalReceipts
open Lean TaxKernel TaxKernel.Global

private def records (g : CanonGlobal) : List (Income × Json) :=
  let raw := (TaxKernel.K.«incomes».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || raw.length != g.incomes.length then []
  else g.incomes.zip raw

private def special (income : Income) (record : Json) : Bool :=
  income.kind == .rent && ["furnishedLease", "sublease"].contains (TaxKernel.K.«rentClass».str record)

private def routeIncome (model : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let items := records g
  if items.any (fun (income, record) => special income record) then
    model.route { g with incomes := items.filterMap (fun (income, record) =>
      if special income record then none else some income) }
  else model.route g

private def assessment (g : CanonGlobal) (income : Income) (record : Json) (index : Nat) : Except String Charge := do
  let amount ← (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).mapError
    (fun _ => "gross receipt must be stated in nonnegative whole denars")
  if TaxKernel.K.«amountBasis».str record != "gross" || TaxKernel.K.«currency».str record != "MKD" then
    throw "gross receipt in denars is not established"
  if TaxKernel.K.«propertyCountry».str record != "MK" || TaxKernel.K.«payerResident».readFlag record != .flag true then
    throw "domestic property and payer are not established"
  match TaxKernel.K.«foreign».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "foreign receipts and credits are not computed"
  if (TaxKernel.K.«person».propVal record).any (fun value => value.getNat?.toOption != some income.person) then
    throw "recipient index must be a nonnegative integer"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[income.person]? | throw "individual recipient is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true then throw "individual residence is not established"
  if TaxKernel.K.«grossIncludesTenantCosts».readFlag record != .flag true then
    throw "inclusion of all qualifying tenant-paid costs in gross is not established"
  if (TaxKernel.K.«withheld».propVal record).any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding or credits are not computed"
  match TaxKernel.K.«adjustedAssessment».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "an adjusted assessment or a correction is not computed"
  let (year, _, _) ← MkGlobal.Residence.dateParts record "date"
  if year != g.year then throw "receipt date must be in the rule year"
  let payerArticle ← match TaxKernel.K.«payerKeepsBooks».readFlag record with
    | .flag true => pure "80(1) point 4, 84–85, 92"
    | .flag false =>
      if TaxKernel.K.«payer».str record == "individual" then pure "87(1) point 1, 88(1) points 1–2, 93"
      else throw "an individual non-bookkeeping payer is not established"
    | _ => throw "payer bookkeeping status is not established"
  let (basis, paragraph) ← if TaxKernel.K.«rentClass».str record == "furnishedLease" then do
      if !(["residential", "business"].contains (TaxKernel.K.«premisesUse».str record)) then
        throw "furnished residential or business premises are not established"
      if (TaxKernel.K.«upstreamRentPaid».propVal record).isSome then throw "lease and sublease facts conflict"
      if amount * 85 % 100 != 0 then throw "fractional denar basis is not computed"
      pure (amount * 85 / 100, "2")
    else do
      let paid ← (record.getObjVal? TaxKernel.K.«upstreamRentPaid».name >>= Json.getNat?).mapError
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
