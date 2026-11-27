import ToGlobal.Y2026.Model

namespace ToGlobal.RetirementAge
open TaxKernel TaxKernel.Global Lean

def eligible (adult : Adult) (facts : Json) (number : Nat) : Int × List String := Id.run do
  let wages := pos adult.wages
  if wages == 0 then return (0, [])
  let notified := intField facts "toNrbfNotifiedRetirementAge"
  let limit := if 60 < notified && notified ≤ 70 then notified.toNat else 60
  let age := adult.age
  let label := s!"NRBF Act ss 2, 19-20, adult {number}"
  let invalid := notified != 0 && (notified < 60 || 70 < notified)
  if invalid && 60 ≤ age && age ≤ 70 then
    return (0, [label ++ ": retirement-age notice outside statutory range; contribution not computed"])
  if age < 15 || limit < age then return (0, [])
  if age == 15 || age == limit then
    let covered := intField facts "toNrbfAgeEligibleWages"
    if 0 < covered && covered ≤ wages then return (covered, [])
    return (0, [label ++ ": year-end age crosses an eligibility boundary; age-eligible insurable wages not established"])
  return (wages, [])

def adjustment (household : Canon) : Int × List String := Id.run do
  if household.str? "toSector" == some "public" then return (0, [])
  let facts := arrField household.raw "adults"
  let mut reduction := 0
  let mut notes := []
  for (adult, idx) in household.adults.zipIdx do
    let (base, missing) := eligible adult (facts[idx]?.getD Json.null) (idx + 1)
    let contribution := fun wage => divR .down (ToTax.nrbfRate * pos wage) BP
    reduction := reduction + contribution adult.wages - contribution base
    notes := notes ++ missing
  return (reduction, notes)

def assess (pit : List String → Canon → Json) (args : List String) (household : Canon) : Json := Id.run do
  let result := pit args household
  let (reduction, notes) := adjustment household
  if reduction == 0 && notes.isEmpty then return result
  let detail := (result.getObjVal? "detail").toOption.getD (Json.mkObj [])
  let changed := result.setObjVal! "employeeSocial" (toJson (intField result "employeeSocial" - reduction))
  let changed := changed.setObjVal! "detail" (detail.setObjVal! "nrbfEmployee" (toJson (intField detail "nrbfEmployee" - reduction)))
  return changed.setObjVal! "unsupported" (.arr (arrField result "unsupported" ++ notes.toArray.map Json.str))

def withAge (model : GlobalModel) : GlobalModel :=
  { model with
    pit := assess model.pit
    unsupported := fun args input => model.unsupported args input ++ (adjustment (model.route input)).2
    absent := model.absent.map fun item => if item.oecd == .sscEmployer then
      { item with why := "National Retirement Benefits Fund Act ss 19-20 and Second Schedule: employer minimum 7.5% of covered earnings; member-account contributions are not booked as an employer tax" }
      else item }

def dated (model : DatedModel) : DatedModel :=
  { base := withAge model.base, years := model.years.map withAge }

end ToGlobal.RetirementAge
