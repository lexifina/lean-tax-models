import TaxKernel
import TaxKernel.Keys

namespace LvTax.ChildRelief
open TaxKernel

def registered? (household : HouseholdLine) (eligible : Nat) : Option (Nat × Nat) := do
  let entries ← ((household.raw.getObjVal? TaxKernel.K.«lvRegisteredChildReliefs».name).bind (·.getArr?)).toOption
  let [first, second] := entries.toList | none
  let firstCount ← first.getNat?.toOption
  let secondCount ← second.getNat?.toOption
  if firstCount + secondCount ≤ eligible && (secondCount == 0 || household.adults.length == 2) then
    some (firstCount, secondCount) else none -- IIN 13(1)(1): “vienam no apgādniekiem”; 14(1): “pierādāmas dokumentāri”

/-- IIN 13. panta 1. daļas 1) punkts (likumi.lv, redakcija 2025-07-01; 2026-01-01 the same): the relief goes «vienam no
apgādniekiem»; 13. panta 3.2 daļa: where the parents «kopīgi īsteno aizgādību», to the parent they agree on (else the
one the bāriņtiesa names). Marriage plays no part, so the estimate used without lvRegisteredChildReliefs is the same for
married and unmarried two-wage parents (OWN5, 29 Nov 2026, LR7 REVIEW a658844bd59d; both keys use this file). -/
def ordinaryWageParents (household : HouseholdLine) : Bool :=
  household.adults.length == 2 &&
  household.adults.all (fun adult => 0 < adult.wages && adult.selfEmployment == 0 && adult.pension == 0) &&
  !(household.bool? "lvPensioner").getD false && household.interest == 0 && household.dividends == 0 &&
  household.capitalGains == 0 && household.rentalIncome == 0 && household.charitable == 0 && household.pensionContributions == 0

def counts (household : HouseholdLine) (eligible : Nat) (otherSplit : Unit → Nat) : Nat × Nat :=
  if eligible == 0 then (0, 0)
  else if (household.raw.getObjVal? TaxKernel.K.«lvRegisteredChildReliefs».name).isOk then
    (registered? household eligible).getD (0, 0)
  else match household.adults with
    | [first, second] =>
      if ordinaryWageParents household then
        if first.wages ≥ second.wages then (eligible, 0) else (0, eligible)
      else let firstCount := min eligible (otherSplit ()); (firstCount, eligible - firstCount)
    | _ => (eligible, 0)

def notes (household : HouseholdLine) (eligible : Nat) : List String :=
  if (household.raw.getObjVal? TaxKernel.K.«lvRegisteredChildReliefs».name).isOk then
    if (registered? household eligible).isSome then [] else
      ["IIN 13, 14: invalid lvRegisteredChildReliefs. Supply two nonnegative whole-year registered counts in adult order, together no greater than the eligible children. No child relief applied."]
  else if eligible == 0 || household.adults.length != 2 then []
  else if ordinaryWageParents household then
    ["IIN 13, 14: no registered claimant supplied; ordinary two-wage-parent estimate assigns children to the higher taxable wage (first adult if tied). This is a household assumption, not a statutory priority. Supply lvRegisteredChildReliefs for an actual whole-year allocation."]
  else ["IIN 13, 14: no registered claimant supplied; estimated split minimises household tax. Supply lvRegisteredChildReliefs for an actual whole-year allocation."]

end LvTax.ChildRelief
