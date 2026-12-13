import ToGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ToGlobal.RetirementAge
open TaxKernel TaxKernel.Global Lean

def eligible (adult : Adult) (facts : Json) (number : Nat) : Int × List String := Id.run do
  let wages := pos adult.wages
  if wages == 0 then return (0, [])
  let notified := TaxKernel.K.«toNrbfNotifiedRetirementAge».int facts
  let limit := if 60 < notified && notified ≤ 70 then notified.toNat else 60
  let age := adult.age
  let label := s!"NRBF Act ss 2, 19-20, adult {number}"
  let invalid := notified != 0 && (notified < 60 || 70 < notified)
  if invalid && 60 ≤ age && age ≤ 70 then
    return (0, [label ++ ": retirement-age notice outside statutory range; contribution not computed"])
  if age < 15 || limit < age then return (0, [])
  if age == 15 || age == limit then
    let covered := TaxKernel.K.«toNrbfAgeEligibleWages».int facts
    if 0 < covered && covered ≤ wages then return (covered, [])
    return (0, [label ++ ": year-end age crosses an eligibility boundary; age-eligible insurable wages not established"])
  return (wages, [])

def adjustment (household : HouseholdLine) : Int × List String := Id.run do
  if household.str? "toSector" == some "public" then return (0, [])
  let facts := TaxKernel.K.«adults».arr household.raw
  let mut reduction := 0
  let mut notes := []
  for (adult, idx) in household.adults.zipIdx do
    let (base, missing) := eligible adult (facts[idx]?.getD Json.null) (idx + 1)
    let contribution := fun wage => divR .down (ToTax.nrbfRate * pos wage) BP
    reduction := reduction + contribution adult.wages - contribution base
    notes := notes ++ missing
  return (reduction, notes)

def assess (pit : List String → HouseholdLine → Json) (args : List String) (household : HouseholdLine) : Json := Id.run do
  let result := pit args household
  let (reduction, notes) := adjustment household
  if reduction == 0 && notes.isEmpty then return result
  let detail := (result.getObjVal? TaxKernel.K.«detail».name).toOption.getD (Json.mkObj [])
  let changed := result.setObjVal! TaxKernel.K.«employeeSocial».name (toJson (TaxKernel.K.«employeeSocial».int result - reduction))
  let changed := changed.setObjVal! TaxKernel.K.«detail».name (detail.setObjVal! TaxKernel.K.«nrbfEmployee».name (toJson (TaxKernel.K.«nrbfEmployee».int detail - reduction)))
  return changed.setObjVal! TaxKernel.K.«unsupported».name (.arr (TaxKernel.K.«unsupported».arr result ++ notes.toArray.map Json.str))

def withAge (model : GlobalModel) : GlobalModel :=
  { model with
    pit := assess model.pit
    unsupported := fun args input => model.unsupported args input ++ (adjustment (model.route input)).2
    absent := model.absent.map fun item => if item.oecd == .sscEmployer then
      { item with why := "National Retirement Benefits Fund Act ss 19-20 and Second Schedule: employer minimum 7.5% of covered earnings; member-account contributions are not booked as an employer tax" }
      else item }

def dated (model : DatedModel) : DatedModel :=
  { base := withAge model.base, years := model.years.map withAge }

-- provenance: statute (NRBF Act Cap. 8.08 s. 2 "\"employee\" means any person aged 15 years or more and under the retirement age", "\"retirement age\" means 60 years or any older age up to 70 years which an employer n[otifies]")
-- wages 30 000; covered = age-eligible wages fact for a boundary age (15 or the limit); notice outside 60-70 with age 60-70 gives a note
#guard (let r := eligible { age := 14, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) 1; (r.1, r.2.isEmpty)) == (0, true)
#guard (let r := eligible { age := 15, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) 1; (r.1, r.2.isEmpty)) == (0, false)
#guard (let r := eligible { age := 15, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (4321, true)
#guard (let r := eligible { age := 16, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) 1; (r.1, r.2.isEmpty)) == (30000, true)
#guard (let r := eligible { age := 59, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) 1; (r.1, r.2.isEmpty)) == (30000, true)
#guard (let r := eligible { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (4321, true)
#guard (let r := eligible { age := 61, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (0, true)
#guard (let r := eligible { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (60 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (4321, true)
#guard (let r := eligible { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (61 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) 1; (r.1, r.2.isEmpty)) == (30000, true)
#guard (let r := eligible { age := 61, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (61 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (4321, true)
#guard (let r := eligible { age := 62, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (61 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (0, true)
#guard (let r := eligible { age := 70, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (70 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (4321, true)
#guard (let r := eligible { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (59 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (0, false)
#guard (let r := eligible { age := 59, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (59 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) 1; (r.1, r.2.isEmpty)) == (30000, true)
#guard (let r := eligible { age := 70, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (71 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (0, false)
#guard (let r := eligible { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (71 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (0, false)
#guard (let r := eligible { age := 71, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (71 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (0, true)
#guard (let r := eligible { age := 71, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (75 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) 1; (r.1, r.2.isEmpty)) == (0, true)

end ToGlobal.RetirementAge
