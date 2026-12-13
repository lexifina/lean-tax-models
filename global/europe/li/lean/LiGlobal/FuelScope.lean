import LiGlobal.F2Excise2
import TaxKernel.Keys
import TaxKernel.KeyRead
import LiGlobal.FamilyIds

namespace LiGlobal.FuelScope
open TaxKernel TaxKernel.Global Lean

inductive Treatment where
  | ordinary | outside | unresolved
  deriving BEq

def classify (spend : Spend) (raw : Json) : Treatment := Id.run do
  if ![Good.petrol, .diesel].contains spend.good || F2Excise2.empty spend then return .ordinary
  let ordinaryFlag := fun key => [Json.null, .bool false].contains (raw.getObjValD key)
  if raw.getObjValD TaxKernel.K.«exciseExempt».name == .bool true || raw.getObjValD TaxKernel.K.«freeport».name == .bool true then return .outside
  let headings := if spend.good == .petrol then ["27101211"] else ["27101912", "27101919", "27102010"]
  let codeOK := fun key => match raw.getObjValD key with
    | .null => true
    | .str code => code == "" || headings.contains (code.replace "." "")
    | _ => false
  let productOK := fun key => match raw.getObjValD key with
    | .null => true
    | .str product => product == "" || product == spend.good.name || headings.contains (product.replace "." "")
    | _ => false
  if !codeOK "hs" || !productOK "exciseGood" || !productOK "sub" ||
      !ordinaryFlag "exciseTravellerPersonalUse" || !ordinaryFlag "exciseExempt" || !ordinaryFlag "freeport" ||
      !ordinaryFlag "exciseRefundClaimed" || ![Json.null, .str "road"].contains (raw.getObjValD TaxKernel.K.«fuelUse».name) ||
      ![Json.null, toJson (15 : Int)].contains (raw.getObjValD TaxKernel.K.«volumeTemperatureC».name) then return .unresolved
  return .ordinary

def indexed (g : CanonGlobal) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (spend, index) => (spend, index, classify spend (raw[index]?.getD Json.null))

def assessed (g : CanonGlobal) : CanonGlobal :=
  { g with consumption := (indexed g).map fun (spend, _, treatment) =>
      if treatment == .ordinary then spend else { spend with amount := 0, quantity := 0 } }

def notes (g : CanonGlobal) : List String :=
  (indexed g).filterMap fun (_, index, treatment) => if treatment == .unresolved then
    some ("5121 Motor fuel: consumption[" ++ toString index ++ "]: tariff class, use, relief or volume at 15 °C not determined; not computed (SR 641.613 Art. 1)") else none

private def heatingDuty (raw : Json) (index : Nat) : Except String (Option Charge) := do
  let value := fun key => raw.getObjValD key
  let name := "Mineralölsteuer auf Heizöl"
  let scope := s!"5121 Heizöl: consumption[{index}]: ordinary domestic duty-paid heating delivery not established"
  let documented := value "heatingOilInvoiceUseRestriction" == .str "heatingOnlyAtPreferentialRate"
  let neutral := fun key => [Json.null, .bool false].contains (value key)
  if value "freeport" == .bool true || value "exciseExempt" == .bool true then
    if documented then throw scope else return none
  if !documented || ![Json.null, .str "freeCirculation"].contains (value "taxRelease") ||
      ![Json.null, .str "LI", .str "CH"].contains (value "releaseCountry") ||
      ![Json.null, .str "heating"].contains (value "fuelUse") ||
      ["freeport", "customsExclusionArea", "exciseExempt", "exciseRefundClaimed", "exciseTravellerPersonalUse", "connectedToEngine"].any (fun key => !neutral key) ||
      ["hs", "tariffCode"].any (fun key => ![Json.null, .str "2710.1992", .str "27101992"].contains (value key)) then throw scope
  let grade := TaxKernel.K.«sub».str raw
  let statute := "MinöStG Art. 1, 3–4, 12–15, Anhang 1, Zolltarif 2710.1992; MinöStV Art. 16 und 24: zu Feuerungszwecken, Verwendungsvorbehalt; nur Mineralölsteuer, ohne CO₂-Abgabe"
  let event := s!"heatingOil[{index}]"
  let units ← match grade with
    | "extraLightHeatingOil" => do
      if ![Json.null, .bool true].contains (value "dyed") || ![Json.null, .bool true].contains (value "fiscallyMarked") ||
          (value "volumeTemperatureC").getNat?.toOption != some 15 then throw (scope ++ "; extra-light grade, marking or volume at 15 °C not established")
      let some volume := (value "quantity").getNat?.toOption | throw (scope ++ "; volume at 15 °C required")
      if volume == 0 then throw (scope ++ "; positive volume at 15 °C required")
      pure (volume, 3, 1000000, "; extraleicht: 3.00 Franken je 1000 l bei 15 °C")
    | "mediumHeatingOil" | "heavyHeatingOil" => do
      let some grams := (value "massG").getNat?.toOption | throw (scope ++ "; net mass required for medium or heavy grade")
      if grams == 0 then throw (scope ++ "; positive net mass required")
      pure (grams, 36, 10000000, "; mittel und schwer: 3.60 Franken je 1000 kg")
    | _ => throw (scope ++ "; product grade not determined")
  let (amount, numerator, denominator, basis) := units
  return some (charge .excise name (Int.ofNat amount) id (fun _ => Int.ofNat (amount * numerator / denominator))
    (event := event) (bearer := .consumer) (statute := statute ++ basis))

private def heatingResults (g : CanonGlobal) : List (Except String (Option Charge)) :=
  let rows := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.filterMap fun (item, index) =>
    let raw := rows[index]?.getD .null
    if item.good != .heatingOil || (F2Excise2.empty item && (raw.getObjValD TaxKernel.K.«massG».name).getNat?.toOption.getD 0 == 0) then none
    else some (heatingDuty raw index)

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if (family.id == some LiGlobal.FamilyIds.fam5121VerbrauchssteuernSchweizerRechtZo) then { family with run := fun args g prev => family.run args (assessed g) prev ++ (heatingResults g).filterMap (fun result => result.toOption.join) } else family
    unsupported := fun args g =>
      let base := model.unsupported args g ++ (heatingResults g).filterMap (fun result => match result with | .error reason => some reason | .ok _ => none)
      if (indexed g).all (fun (_, _, treatment) => treatment == .ordinary) then base else
        let rules := if g.year == 2026 then F2Excise2.rules26 else F2Excise2.rules25
        let hidden := (F2Excise2.lacking rules g).filter (! (F2Excise2.lacking rules (assessed g)).contains ·)
        base.filter (!hidden.contains ·) ++ notes g }

end LiGlobal.FuelScope
