import BgGlobal.Y2026.Pit.Social
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace BgLossActivity
open Lean TaxKernel TaxKernel.Global

private def declared (adult : Json) := (adult.getObjVal? TaxKernel.K.«bgProfessionalLossMonths».name).toOption

private def activeMonths? (adult : Json) (income : Int) : Option (List Nat) := do
  let calendar := List.range 12
  match declared adult with
  | none => return if income < 0 then calendar else []
  | some raw =>
    let values ← raw.getArr?.toOption
    let months ← values.toList.mapM fun value => value.getNat?.toOption
    guard (months.all fun month => 1 ≤ month && month ≤ 12)
    return calendar.filter fun month => months.contains (month + 1)

/-- КСО чл. 6, ал. 8–9 и 11; ЗЗО чл. 40, ал. 1, т. 2. The minimum applies in active months,
not to the loss itself. Employment takes priority up to the month's ceiling. -/
def minimum (year : Nat) (adult : Json) (income wages : Int) (june january : Bool) : Int :=
  if !(year == 2025 || year == 2026) || income > 0 then 0 else
  let active := (activeMonths? adult income).getD []
  (BgTax26.monthlyParts (max 0 wages)).foldl (fun total (month, wage) =>
    if !active.contains month then total else
    let period := if june then 5 else if january then 0 else month
    total + min (BgTax26.minSelfInsuredY year period) (max 0 (BgTax26.maxInsurableY year period - wage))) 0

def notes (household : HouseholdLine) : List String := Id.run do
  if !(household.year == 2025 || household.year == 2026) then return []
  let inputs := (TaxKernel.K.«adults».arr household.raw).toList
  let people := (household.adults.zip inputs).take 2
  let annual := people.any fun (person, raw) =>
    person.selfEmployment < 0 && person.pension == 0 && (declared raw).isNone
  let invalid := people.any fun (person, raw) =>
    person.selfEmployment ≤ 0 && person.pension == 0 && (activeMonths? raw person.selfEmployment).isNone
  return (if annual then ["KSO art. 6(9): annual professional loss assumes twelve active months; bgProfessionalLossMonths can specify active whole months (1–12)"] else []) ++
    (if invalid then ["KSO art. 6(9): invalid bgProfessionalLossMonths; professional minimum not assessed for that adult"] else [])

end BgLossActivity
