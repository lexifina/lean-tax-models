import ToGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ToGlobal.TariffItems
open TaxKernel TaxKernel.Global Lean

def fuel (good : Good) : Bool := [.petrol, .diesel, .heatingOil].contains good

def fuelItems : List String := ["2710.12.11", "2710.12.12", "2710.12.13", "2710.12.14", "2710.12.19",
  "2710.19.11", "2710.19.12", "2710.19.13", "2710.19.19", "2710.20.00", "2710.91.00", "2710.99.00"]

def importedOther : List String := ["2401.10.90", "2401.20.90", "2401.30.90", "2402.10.90", "2402.90.90",
  "2403.11.90", "2403.19.90", "2403.91.90", "2403.99.90"]

def itemRule (good : Good) (item : String) (origin : Option Bool) : Option ExciseRule := Id.run do
  if fuel good && (item.isEmpty || fuelItems.contains item) then
    return some {
      good, name := "Excise tax (petroleum fuels)", perUnitNum := 65, perUnitDen := 100,
      statute := "Excise Tax (Amendment) (No.3) Order 2021 s 2, listed heading 2710 oils: 65 seniti per litre" }
  let cigarette := good == .cigarettes
  if !cigarette && good != .tobaccoOther then return none
  if cigarette && item == "2402.20.11" && origin != some true then
    return some {
      good, name := "Excise tax (tobacco, made in Tonga)", perKgNum := 300,
      statute := "Excise Tax (Amendment) Order 2022 s 2, 2402.20.11: locally grown tobacco, TOP 300 per kg" }
  if origin != some true && (if cigarette then item == "2402.20.19" else ["2402.10.10", "2402.90.10"].contains item) then
    return some {
      good, name := "Excise tax (tobacco, made in Tonga)", perKgNum := 580,
      statute := s!"Excise Tax (Amendment) (No.2) Order 2020 para (4), {item}: TOP 580 per kg" }
  if origin != some false && (if cigarette then item == "2402.20.90" || (item.isEmpty && origin == some true)
                              else importedOther.contains item) then
    return some {
      good, name := "Excise tax (tobacco, imported)", perKgNum := 750,
      statute := s!"Excise Tax (Amendment) (No.2) Order 2020 para (4), {if item.isEmpty then "2402.20.90" else item}: TOP 750 per kg" }
  return none

def assess (input : CanonGlobal) : List Charge × List String := Id.run do
  let raw := TaxKernel.K.«consumption».arr input.raw
  let mut charges := []
  let mut missing := []
  for ((spend, extra), idx) in (consumptionX input).zipIdx do
    let origin := if extra.imported then some true else ((raw[idx]?.getD Json.null).getObjValAs? Bool "imported").toOption
    let tobacco := spend.good == .cigarettes || spend.good == .tobaccoOther
    match itemRule spend.good extra.sub origin with
    | some rule =>
      if tobacco && extra.massG < 0 then
        missing := s!"5121 tobacco, line {idx + 1}: massG is required for a per-kilogram duty" :: missing
      else
        let charge := rule.toCharge input.year spend extra
        if charge.due > 0 then charges := charge :: charges
    | none =>
      if tobacco || fuel spend.good then
        missing := s!"5121 {spend.good.name}, line {idx + 1}: tariff item not established by the product and origin" :: missing
  return (charges.reverse, missing.reverse)

def withItems (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family => if family.id == some ToGlobal.FamilyIds.fam5121ExciseTax then
      { family with run := fun _ input _ => (assess input).1 } else family
    unsupported := fun args input =>
      ((model.unsupported args input).filter fun note => !note.startsWith "5121 Excise tax: tobacco is taxed per kg") ++ (assess input).2 }

def dated (model : DatedModel) : DatedModel :=
  { base := withItems model.base, years := model.years.map withItems }

-- provenance: statute (Excise Tax (Amendment) (No.3) Order 2021 cl. 2 "65 seniti per lt"; Order 2022 cl. 2 "2402.20.11 ----Cigarettes manufactured in Tonga $300 per kg"; Order 2020 No. 2 "2402.10.10 --- Manufactured in Tonga $580 per kg", "2401.10.90 ---Other $750 per kg")
#guard (itemRule .petrol "" none).map (fun r => (r.perUnitNum, r.perUnitDen)) == some (65, 100)
#guard (itemRule .diesel "2710.19.11" none).map (fun r => (r.perUnitNum, r.perUnitDen)) == some (65, 100)
#guard (itemRule .cigarettes "2402.20.11" none).map (·.perKgNum) == some 300
#guard (itemRule .cigarettes "2402.20.19" none).map (·.perKgNum) == some 580
#guard (itemRule .tobaccoOther "2402.10.10" none).map (·.perKgNum) == some 580
#guard (itemRule .cigarettes "2402.20.90" (some true)).map (·.perKgNum) == some 750
#guard (itemRule .tobaccoOther "2401.10.90" (some true)).map (·.perKgNum) == some 750

end ToGlobal.TariffItems
