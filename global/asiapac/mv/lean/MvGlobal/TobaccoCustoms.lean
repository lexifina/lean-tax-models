import MvGlobal.Sub
import TaxKernel.Global2.Customs
import MvGlobal.Z2Excise1
import TaxKernel.Keys
import TaxKernel.KeyRead
import MvGlobal.FamilyIds

namespace MvGlobal.TobaccoCustoms
open Lean TaxKernel TaxKernel.Global

private def replacement : MvGlobal.MvSub := MvGlobal.MvSub.«approvedNicotineReplacement»

private def classified (item : Spend) (detail : SpendX) : Bool :=
  (item.good == .tobaccoOther && [MvGlobal.MvSub.«bidi», MvGlobal.MvSub.«heatedTobaccoStick», MvGlobal.MvSub.«vapeLiquid», replacement].contains (MvGlobal.MvSub.ofText detail.sub)) ||
  (item.good == .medicines && MvGlobal.MvSub.ofText detail.sub == replacement)

private def legacyBasket (facts : CanonGlobal) : CanonGlobal :=
  let lines := (consumptionX facts).zipIdx
  if !(lines.any fun ((item, detail), _) => classified item detail) then facts else
    let retained := lines.filter fun ((item, detail), _) => !(classified item detail)
    let rawLines := TaxKernel.K.«consumption».arr facts.raw
    let retainedRaw := (retained.map fun (_, idx) => rawLines[idx]?.getD .null).toArray
    { facts with
      consumption := retained.map (fun ((item, _), _) => item)
      raw := facts.raw.setObjVal! TaxKernel.K.«consumption».name (.arr retainedRaw) }

private def laterRate (year : Nat) (date : String) : Except String Bool :=
  if date == "" && year == 2025 then .ok false else
    match dateKey? date with
    | none => .error "give the effective customs assessment date"
    | some key =>
      let month := key / 100 % 100
      let leap := isLeapYear (key / 10000)
      let monthEnd := if month == 12 then daysInYear (key / 10000) else daysBeforeMonth leap (month + 1)
      if key % 100 > monthEnd - daysBeforeMonth leap month then
        .error "give a valid effective customs assessment date"
      else if key < 20250101 || key > 20261231 then .error "customs assessment date outside the modelled period"
      else .ok (key >= 20260702)

private def outcome (year : Nat) (item : Spend) (detail : SpendX) (customs : CustomsX) : Except String (Option Charge) := do
  if MvGlobal.MvSub.ofText detail.sub == MvGlobal.MvSub.«vapeLiquid» then return ← .error "ordinary tariff not computed for prohibited vaping imports (Tobacco Control Act s. 10-1)"
  if customs.origin == TaxKernel.Global.OriginIn.domestic || customs.origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.MV) then
    if detail.imported then return ← .error "import status contradicts the domestic origin"
    else return none
  if !detail.imported && customs.origin == TaxKernel.Global.OriginIn.absent then return ← .error "give import status or foreign origin"
  let later ← laterRate year detail.date.text
  if MvGlobal.MvSub.ofText detail.sub == replacement then
    if !later then return ← .error "cessation product's earlier tariff classification and reliefs are not modelled"
    return some (flatCharge .excise "Import duty (cessation products)" 0 (event := detail.sub) (bearer := .consumer)
      (statute := "Export-Import Act s. 7(ހ), Chapter 24(ޅ); Law 5/2026 ss. 4 and 6") (base := max 0 customs.customsValue))
  if customs.customsValue < 0 then return ← .error "give the assessed customsValue; retail spend is not the customs base"
  if item.quantity ≤ 0 ∨ item.quantity % 1000 ≠ 0 then return ← .error "give a positive whole-stick quantity (thousandths of a stick)"
  let specific : Int := if later then 4 else 8
  let rate : Int := if later then 3000 else 5000
  let provision := if later then "Law 5/2026 ss. 3 and 6" else "Law 19/2024 ss. 2 and 7"
  let entry := if MvGlobal.MvSub.ofText detail.sub == MvGlobal.MvSub.«bidi» then "(ނ)" else "(ބ)"
  let name := if MvGlobal.MvSub.ofText detail.sub == MvGlobal.MvSub.«bidi» then "Import duty (bidis)" else "Import duty (heated tobacco sticks)"
  return some (charge .excise name customs.customsValue id
    (fun value => value * rate / 10000 + item.quantity / 1000 * specific)
    (event := detail.sub) (bearer := .consumer)
    (statute := s!"Export-Import Act s. 7(ހ), Chapter 24{entry}; {provision}; assessed customs value"))

private def outcomes (facts : CanonGlobal) : List (Nat × Except String (Option Charge)) :=
  (consumptionC facts).zipIdx.filterMap fun ((item, detail, customs), idx) =>
    if classified item detail then some (idx, outcome facts.year item detail customs) else none

def applyTo (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if (family.id != some MvGlobal.FamilyIds.fam5121ImportDutyOnTobaccoAgentZ2) then family else
        { family with run := fun args facts previous =>
            family.run args (legacyBasket facts) previous ++
            (outcomes facts).filterMap (fun (_, assessed) => assessed.toOption.join) },
    unsupported := fun args facts => model.unsupported args (legacyBasket facts) ++
      (outcomes facts).filterMap fun (idx, assessed) => match assessed with
        | .error reason => some s!"5121 Import duty: consumption[{idx}]: {reason} (grade C)"
        | .ok _ => none }

-- provenance: property (Gregorian calendar date validation of the customs assessment date: 2026-02-29, 2026-04-31, 2026-11-31 invalid; 2026-12-31 valid; 2028-02-29 is outside the modelled period 2025-2026)
#guard (laterRate 2026 "2026-02-29").toBool == false && (laterRate 2026 "2026-02-28").toBool
#guard (laterRate 2026 "2026-04-31").toBool == false && (laterRate 2026 "2026-11-31").toBool == false
#guard (laterRate 2026 "2026-12-31").toOption == some true && (laterRate 2026 "2026-01-31").toOption == some false
#guard (laterRate 2026 "2027-01-01").toBool == false && (laterRate 2026 "2024-12-31").toBool == false && (laterRate 2026 "2025-01-01").toOption == some false

end MvGlobal.TobaccoCustoms
