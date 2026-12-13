import TdTax.Basic
import TdGlobal.EventYear
import TaxKernel.Global2.Stack
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.WageItems
open Lean TaxKernel TaxKernel.Global

private def title := "IRPP sur salaires supplémentaires"

private def addition (household : HouseholdLine) (row : Json) : Except String (Nat × Int) := do
  let fields := fun key => (row.getObjVal? key).toOption
  let some amount := (fields "amount").bind (·.getNat?.toOption) | throw "nonnegative gross amount not established"
  let some index := (match fields "person" with | none => some 0 | some value => value.getNat?.toOption) | throw "recipient not identified"
  let some adult := (TaxKernel.K.«adults».arr household.raw)[index]? | throw "recipient outside the household"
  unless TdTax.ordinaryResident adult do throw "recipient outside ordinary resident assessment"
  unless (EventYear.ofRow household.year row) == some household.year &&
    (fields "year").all (fun value => value.getNat?.toOption == some household.year) do throw "receipt outside the assessment year or date unclear"
  unless (fields "foreign").all (· == .bool false) && ["sourceCountry", "workCountry"].all (fun key =>
    (fields key).all (fun value => value.getStr?.toOption.any (fun place => place.toUpper == "TD"))) do throw "source or treaty treatment undetermined"
  unless (fields "withheld").all (fun value => value.getNat?.toOption == some 0) do throw "withholding and its credit not settled"
  if household.adults.length > 1 && (household.int? "cnpsEmployee").getD 0 != 0 then throw "household contributions not attributed to recipients"
  if (adult.getObjVal? TaxKernel.K.«tdMonthlyPay».name).isOk then throw "reconciliation with reported monthly pay components needed"
  return (index, Int.ofNat amount)

private def assess (model : GlobalModel) (args : List String) (entity : CanonGlobal) : List Charge × List String := Id.run do
  if entity.entity != .household then return ([], [])
  let rows := (TaxKernel.K.«incomes».arr entity.raw).toList.filter (fun row => TaxKernel.K.«kind».str row == "wages" &&
    (row.getObjVal? TaxKernel.K.«amount».name).toOption.bind (·.getInt?.toOption) != some 0)
  if rows.isEmpty then return ([], [])
  let household := model.route entity
  let mut extras := []
  let mut notes := []
  for row in rows do
    match addition household row with
    | .ok item => extras := item :: extras
    | .error why => notes := s!"CGI arts. 1–2: itemised wages not assessed: {why}." :: notes
  if extras.isEmpty then return ([], notes.reverse)
  let read := fun (input : HouseholdLine) => ((model.pit args input).getObjVal? TaxKernel.K.«detail».name).toOption
  let before := read household
  let after := read (StackField.wages.addAll household extras)
  let delta := fun key => do
    let previous ← before
    let current ← after
    let previousValue ← (previous.getObjVal? key).toOption.bind (·.getInt?.toOption)
    let currentValue ← (current.getObjVal? key).toOption.bind (·.getInt?.toOption)
    return currentValue - previousValue
  let some due := delta "irppTravail" | return ([], "Annual wage IRPP not available for additional receipts." :: notes.reverse)
  let some base := delta "taxableIncome" | return ([], "Annual taxable wage base not available for additional receipts." :: notes.reverse)
  let item := flatCharge .pit title due (base := base) (statute := "CGI arts. 1 et 2, LF 2026 arts. 3–4 (ancien/nouveau) : barème annuel des revenus du travail ; complément sur salaires ordinaires de source tchadienne.")
  return ([item], notes.reverse ++ ["Additional ordinary domestic wages: the separate IRPP line is the increase in annual wage tax, before credits, using the embedded wage-base estimate. No additional PSA, employee or employer contributions are priced on these receipts."])

def attach (model : GlobalModel) : GlobalModel :=
  let family : Family := { name := title, covers := [.pit], run := fun args entity _ => (assess model args entity).1 }
  { model with families := model.families ++ [family], unsupported := fun args entity => model.unsupported args entity ++ (assess model args entity).2 }

end TdGlobal.WageItems
