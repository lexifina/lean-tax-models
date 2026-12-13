import NaTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NaGlobal.PensionAttribution
open Lean TaxKernel

def declared (record : Json) (fieldName : String) : Except String (Option Int) := do
  let .ok value := record.getObjVal? TaxKernel.K.«pensionContributions».name | return none
  let .ok amount := value.getInt? | throw (fieldName ++ " is not a whole NAD amount")
  if amount < 0 then throw (fieldName ++ " is negative")
  return some amount

def amounts (household : HouseholdLine) : Except String (Option (List Int)) := do
  let raw := (TaxKernel.K.«adults».arr household.raw).toList
  let personal ← raw.mapM (fun member => declared member "member contribution")
  let total := (← declared household.raw "household contribution total").getD 0
  if !(personal.any fun amount => amount.getD 0 > 0) then return none
  let known := sumInts (personal.map (·.getD 0))
  if total > 0 && (known > total || (personal.all Option.isSome && known != total)) then
    throw "member amounts do not reconcile to the household total"
  let residual := if total > 0 then total - known else 0
  return some (personal.map (·.getD residual))

def rentShare (household : HouseholdLine) (index : Nat) : Int :=
  if household.adults.length == 1 then household.rentalIncome else if index == 0 then half1 household.rentalIncome else half2 household.rentalIncome

def scope (household : HouseholdLine) (values : List Int) : List (Int × List String) :=
  (household.adults.zip values).zipIdx.map fun ((adult, paid), index) =>
    let tradeIncome := pos (adult.wages + adult.selfEmployment + rentShare household index)
    if paid > 0 && (tradeIncome == 0 || (adult.pension > 0 && min paid NaTax.retirementCap > tradeIncome)) then
      (min paid tradeIncome, [s!"1100 Retirement contributions: adult {index + 1}: relief shown only against identified domestic trade income; any further offset is unresolved (Income Tax Act s. 17(1))"])
    else (paid, [])

def pooledShares (household : HouseholdLine) : List Int :=
  if household.adults.length == 1 then [household.pensionContributions]
  else [half1 household.pensionContributions, half2 household.pensionContributions]

def warning (household : HouseholdLine) (allocation : Except String (Option (List Int))) : List String :=
  match allocation with
  | .error reason => ["1100 Retirement contributions: " ++ reason ++ "; PIT shown before disputed deduction (Income Tax Act s. 17)"]
  | .ok none => if household.pensionContributions ≤ 0 then [] else
      (if household.adults.length == 2 then
        ["1100 Retirement contributions: member amounts unspecified; PIT uses an equal split of the household total, not a statutory allocation (Income Tax Act ss. 5(2), 17)"] else []) ++
      (scope household (pooledShares household)).flatMap (·.2)
  | .ok (some values) => (scope household values).flatMap (·.2)

def notes (household : HouseholdLine) := warning household (amounts household)

def adjust (household : HouseholdLine) (original : Out) : Out := Id.run do
  let allocation := amounts household
  let warnings := warning household allocation
  let revised := { original with unsupported := original.unsupported ++ warnings }
  let contributions ← match allocation with
    | .ok none =>
      if household.pensionContributions ≤ 0 then return revised
      pure ((scope household (pooledShares household)).map (·.1))
    | .error _ => pure (List.replicate household.adults.length (0 : Int))
    | .ok (some values) => pure ((scope household values).map (·.1))
  let bases := (household.adults.zip contributions).zipIdx.map fun ((adult, contribution), index) =>
    NaTax.personTI adult (rentShare household index) contribution
  let tax := sumInts (bases.map NaTax.personTax)
  return { revised with incomeTax := tax, detail := original.detail.map fun (key, value) =>
    if key == "taxableIncome" then Out.d key (sumInts bases) else if key == "taxBeforeCredits" then Out.d key tax else (key, value) }

end NaGlobal.PensionAttribution
