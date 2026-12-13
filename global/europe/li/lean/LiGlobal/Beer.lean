import LiGlobal.F2Excise2
import TaxKernel.Keys
import TaxKernel.KeyRead
import LiGlobal.FamilyIds

namespace LiGlobal.Beer
open TaxKernel TaxKernel.Global Lean

private def producerRate (year : Nat) (extra : SpendX) (raw : Json) : Except String (Option (Nat × String)) := do
  if extra.imported then return none
  let eligible := raw.getObjValD TaxKernel.K.«beerReducedRateEligible».name
  if eligible == .bool false then return none
  let output := raw.getObjValD TaxKernel.K.«breweryAnnualProductionHl».name
  let stage := raw.getObjValD TaxKernel.K.«beerAssessmentStage».name
  let originYear := raw.getObjValD TaxKernel.K.«breweryProductionYear».name
  if eligible == .null && output == .null && stage == .null && originYear == .null then return none
  let failure := "domestic producer-specific rate not determined (BStG Art. 14; BStV Arts. 9, 11–12)"
  let some volume := output.getNum?.toOption | throw failure
  if volume.mantissa < 0 || volume.exponent > 9 then throw failure
  let scale := 10 ^ volume.exponent
  let amount := volume.mantissa.toNat
  if eligible == .null && amount ≥ 55000 * scale && stage == .null && originYear == .null then return none
  if eligible != .bool true then throw failure
  if ![Json.null, .bool true].contains (raw.getObjValD TaxKernel.K.«breweryFullCalendarYear».name) ||
      ![Json.null, .bool false].contains (raw.getObjValD TaxKernel.K.«beerProducedUnderLicence».name) then throw failure
  let some suppliedYear := originYear.getNat?.toOption | throw failure
  let officialEstimate := raw.getObjValD TaxKernel.K.«beerOfficialProductionEstimate».name
  let finalDecision := raw.getObjValD TaxKernel.K.«beerFinalAssessment».name
  if stage != .str "firstYearEstimate" && ![Json.null, .bool false].contains officialEstimate then throw failure
  if stage != .str "final" && ![Json.null, .bool false].contains finalDecision then throw failure
  let basis ← if [Json.null, .str "provisional"].contains stage then do
      if suppliedYear + 1 != year || ![Json.null, .bool false].contains (raw.getObjValD TaxKernel.K.«breweryFirstYear».name) then throw failure
      pure "vorläufig nach der Jahresproduktion des Vorjahres (BStG Art. 14 Abs. 7)"
    else if stage == .str "final" then do
      if suppliedYear != year || finalDecision != .bool true then throw failure
      pure "endgültig nach der tatsächlichen Jahresproduktion (BStV Art. 9 Abs. 2)"
    else if stage == .str "firstYearEstimate" then do
      if suppliedYear != year || raw.getObjValD TaxKernel.K.«breweryFirstYear».name != .bool true ||
          officialEstimate != .bool true then throw failure
      pure "vorläufig nach der vom BAZG zugrunde gelegten mutmasslichen Jahresproduktion (BStV Art. 9 Abs. 1)"
    else throw failure
  let reduction := min 40 ((55000 * scale - amount) / (1000 * scale))
  return some (100 - reduction, basis)

private def assess (year : Nat) (spend : Spend) (extra : SpendX) (raw : Json) (event : String) : Except String Charge := do
  let entry := fun cents text => charge .excise "Biersteuer" spend.quantity id (fun volume => volume * cents / 10000000)
    (event := event) (bearer := .consumer) (statute := text)
  let noFlag := fun key => [Json.null, .bool false].contains (raw.getObjValD key)
  if raw.getObjValD TaxKernel.K.«freeport».name == .bool true then return entry 0 "BStG Art. 4: nicht in den steuerrechtlich freien Verkehr überführt"
  if !noFlag "freeport" then throw "release to free circulation not established (Art. 4)"
  let some strength := (raw.getObjValD TaxKernel.K.«abvBp».name).getNat?.toOption | throw "alcohol strength required (Arts. 2, 11 Abs. 2)"
  if strength > 1500 then throw "above 15 Volumenprozent; outside the Biersteuergesetz (Art. 2); other treatment not determined"
  let ordinaryClass := fun key => [Json.null, .str "", .str "beer", .str "maltBeer"].contains (raw.getObjValD key)
  let heading := (TaxKernel.K.«hs».str raw "").replace "." ""
  let code := raw.getObjValD TaxKernel.K.«hs».name
  if !ordinaryClass "sub" || !ordinaryClass "exciseGood" ||
      !(code == .null || code == .str "" || (code.getStr?.isOk && [4, 6, 8].contains heading.length && heading.toList.all Char.isDigit &&
        (heading.startsWith "2203" || (strength ≤ 50 && heading.startsWith "2202")))) then
    throw "tariff class or taxable original gravity of a mixture not determined (BStG Art. 3; BStV Art. 3)"
  if strength ≤ 50 then return entry 0 "BStG Art. 11 Abs. 2: höchstens 0,5 Volumenprozent; keine Steuer"
  if raw.getObjValD TaxKernel.K.«exciseExempt».name == .bool true then return entry 0 "BStG Art. 13: Steuerbefreiung für die bezeichnete Verwendung"
  if !noFlag "exciseExempt" || !noFlag "exciseTravellerPersonalUse" || !noFlag "homeBrew" || !noFlag "exciseRefundClaimed" then
    throw "exempt quantity, use or refund not determined (BStG Arts. 13, 14, 20; BStV Arts. 7–10)"
  let producer ← producerRate year extra raw
  let priced := fun (cents : Int) (text : String) => match producer with
    | none => entry cents text
    | some (percent, basis) =>
      let unitCents := (cents * percent + 50) / 100
      entry unitCents (text ++ s!"; BStG Art. 14 Abs. 1–7: {percent}% des ordentlichen Satzes, {unitCents} Rappen je hl; " ++ basis)
  let some volume := (raw.getObjValD TaxKernel.K.«quantity».name).getNat?.toOption | throw "positive taxable volume required (BStG Art. 10; BStV Art. 4)"
  if volume == 0 then throw "positive taxable volume required (BStG Art. 10; BStV Art. 4)"
  let some gravity := (raw.getObjValD TaxKernel.K.«platoBp».name).getNat?.toOption | throw "measured original gravity required (BStG Art. 10)"
  if gravity == 0 then throw "positive measured original gravity required for alcoholic beer (BStG Art. 10)"
  let tenths := gravity / 10
  if tenths ≤ 100 then return priced 1688 "BStG Art. 10 Abs. 3 und Art. 11 Abs. 1 Bst. a: bis 10,0 Grad Plato; Fr. 16.88 je Hektoliter (ordentlicher Satz)"
  if tenths ≤ 140 then return priced 2532 "BStG Art. 10 Abs. 3 und Art. 11 Abs. 1 Bst. b: von 10,1 bis 14,0 Grad Plato; Fr. 25.32 je Hektoliter (ordentlicher Satz)"
  return priced 3376 "BStG Art. 10 Abs. 3 und Art. 11 Abs. 1 Bst. c: ab 14,1 Grad Plato; Fr. 33.76 je Hektoliter (ordentlicher Satz)"

private def results (g : CanonGlobal) : List (String × Except String Charge) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  (consumptionX g).zipIdx.filterMap fun ((spend, extra), index) =>
    if spend.good != .beer || F2Excise2.empty spend then none else
      let event := s!"beer (consumption[{index}])"
      some (event, assess g.year spend extra (raw[index]?.getD Json.null) event)

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family => if (family.id != some LiGlobal.FamilyIds.fam5121VerbrauchssteuernSchweizerRechtZo) then family else
      { family with run := fun args g previous => family.run args g previous ++ (results g).filterMap (·.2.toOption) }
    unsupported := fun args g =>
      let previous := model.unsupported args g
      if !g.consumption.any (·.good == .beer) then previous else
        let other := g.consumption.any fun spend => [Good.petrol, .diesel, .cigarettes, .wine, .spirits].contains spend.good
        previous.filter (fun text => !text.startsWith "5121 Verbrauchssteuern (Schweizer Recht, Zollvertrag): beer:" &&
          (other || !text.startsWith "excise (Mineralölsteuer, Tabaksteuer, Biersteuer under the customs treaty")) ++
        (results g).filterMap fun (event, outcome) => match outcome with
          | .ok _ => none | .error reason => some s!"5121 Biersteuer: {event}: {reason}; not computed" }

end LiGlobal.Beer
