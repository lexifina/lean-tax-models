import NaGlobal.Y2026.Consumption
import TaxKernel.Global2.Customs
import TaxKernel.Global2.MultiYear
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

namespace NaGlobal.WineDuty
open Lean TaxKernel TaxKernel.Global

inductive Product where
  | sparkling | unfortified | fortified
  deriving BEq

def fromSub (label : String) : Option Product :=
  match label with
  | "sparklingWine" | "sparkling" => some .sparkling
  | "unfortifiedWine" | "unfortified" => some .unfortified
  | "fortifiedWine" | "fortified" => some .fortified
  | _ => none

def fromHs (label : String) : Option (Product × Option Bool) := do
  let code ← hsNormalize label
  if ["220410", "22041000"].contains code then return (.sparkling, none)
  for container in ["21", "22", "29"] do
    for (tail, product, regular) in [("41", Product.unfortified, true), ("42", .unfortified, false), ("51", .fortified, true), ("52", .fortified, false)] do
      if code == "2204" ++ container ++ tail then return (product, some regular)
  none

def nationalEntry (year : Nat) (record : Json) (extra : SpendX) (label : String := "") : Except String (String × Bool) := do
  if (record.getObjVal? TaxKernel.K.«imported».name).isOk && !(record.getObjValD TaxKernel.K.«imported».name).getBool?.isOk then throw "invalid origin classification"
  if extra.imported then throw "imported goods require a determination under the customs provisions, not domestic manufacture"
  let date := TaxKernel.K.«entryForHomeConsumptionDate».str record
  if (date.splitOn "-").map String.length != [4,2,2] then throw "date of entry for home consumption is required; a retail purchase date does not establish it"
  let some (entryYear, month, day) := isoYmd? date | throw "invalid date of entry for home consumption"
  if entryYear != year then throw "entry for home consumption is outside the selected rule year"
  let ordinal := dayOrd entryYear month day
  if ordinal ≥ 20260225 then throw s!"GN 111/2026 heading and excise annex refer to Part 2A, but operative paragraph (a) names Part 1; applicable gross {label}rate not established"
  return (date, ordinal < 20250312)

def result (year : Nat) (record : Json) (extra : SpendX) : Except String Charge := do
  let sub := (TaxKernel.K.«sub».str record).trimAscii.toString
  if (record.getObjVal? TaxKernel.K.«sub».name).isOk && !(record.getObjValD TaxKernel.K.«sub».name).getStr?.isOk then throw "invalid wine subtype"
  let declared := (record.getObjVal? TaxKernel.K.«hs».name).toOption
  let hs := (CustomsX.ofJson record).hsRaw
  let classification := fromHs hs.text
  if declared.isSome && classification.isNone then throw "unclassified or non-wine tariff subheading under 104.15"
  let named := fromSub sub
  if !sub.isEmpty && named.isNone then throw "wine subtype outside the classified fresh-grape wines of 104.15"
  let some product := (classification.map Prod.fst).orElse (fun _ => named) | throw "sparkling, unfortified or fortified fresh-grape wine not identified"
  if let some known := named then
    if known != product then throw "stated wine class and tariff subheading disagree"
  let (date, earlier) ← nationalEntry year record extra "wine "
  let .ok quantity := (record.getObjValD TaxKernel.K.«quantity».name).getInt? | throw "wine quantity in millilitres required"
  if quantity < 0 then throw "wine quantity cannot be negative"
  let strength := (record.getObjValD TaxKernel.K.«abvBp».name).getInt?.toOption
  if (record.getObjVal? TaxKernel.K.«abvBp».name).isOk && strength.isNone then throw "invalid wine strength"
  if let some value := strength then
    if value <= 0 || value > 10000 then throw "wine strength must be positive and no greater than 100 percent"
  let (sparkling, ordinary, fortified, residual, notice) :=
    if earlier then (1783,557,940,27439,"GN 27/2024 (GG 8327)")
    else (1903,595,1004,29291,"GN 97/2025 (GG 8634)")
  let mut cents : Int := sparkling
  let mut divisor : Int := 100000
  let mut volume := quantity
  let mut item := "104.15.01, 2204.10: sparkling wine per litre"
  if product != .sparkling then
    let indicated := classification.bind Prod.snd
    let isRegular := strength.map fun value => if product == .unfortified then decide (450 ≤ value ∧ value ≤ 1650) else decide (1500 ≤ value ∧ value ≤ 2200)
    if let some stated := indicated then
      if let some measured := isRegular then
        if stated != measured then throw "measured strength contradicts the classified tariff subheading"
    let some regular := isRegular.orElse (fun _ => indicated) | throw "wine strength or full classified subheading required"
    if regular then
      cents := if product == .unfortified then ordinary else fortified
      item := if product == .unfortified then "104.15.03/.13/.21: unfortified wine 4.5 to 16.5 percent inclusive, per litre" else "104.15.05/.17/.25: fortified wine 15 to 22 percent inclusive, per litre"
    else
      let some value := strength | throw "actual alcohol strength required for duty per litre of absolute alcohol"
      cents := residual
      volume := quantity * value
      divisor := divisor * 10000
      item := if product == .unfortified then "104.15.04/.15/.23: other unfortified wine, per litre of absolute alcohol" else "104.15.06/.19/.27: other fortified wine, per litre of absolute alcohol"
  return charge .excise "Excise duty on classified wine" quantity id (fun _ => volume * cents / divisor)
    (event := if sub.isEmpty then hs.text else sub) (bearer := .consumer)
    (statute := s!"Customs and Excise Act 20/1998 ss. 1, 51(1), 54(1); Schedule 1 Part 2A {item}; {notice}; gross duty at entry {date}")

def wineLine (spend : Spend) (record : Json) : Bool :=
  spend.good == .wine || (spend.good == .other && ((fromHs (CustomsX.ofJson record).hsRaw.text).isSome || (fromSub (TaxKernel.K.«sub».str record)).isSome))

def statedOther (record : Json) : Option Good :=
  match TaxKernel.K.«sub».str record with
  | "otherMaltBeer" => some .beer
  | "whiskyInContainersUpToTwoLitres" => some .spirits
  | "otherTobaccoCigarettes" => some .cigarettes
  | _ => none

def domesticItem (record : Json) : Option Good :=
  match (CustomsX.ofJson record).hsRaw.code? with
  | some "22030090" => some .beer
  | some "22083010" => some .spirits
  | some "24022090" => some .cigarettes
  | _ => none

def otherLine (spend : Spend) (record : Json) : Bool :=
  [Good.beer, .spirits, .cigarettes].contains spend.good || (spend.good == .other && ((domesticItem record).isSome || (statedOther record).isSome))

def otherDuty (year : Nat) (spend : Spend) (record : Json) (extra : SpendX) : Except String Charge := do
  let (date, earlier) ← nationalEntry year record extra
  let coded := domesticItem record
  let stated := statedOther record
  if (record.getObjVal? TaxKernel.K.«hs».name).isOk && (coded.isNone || ((record.getObjValD TaxKernel.K.«hs».name).getNum?.isOk && !(record.getObjValD TaxKernel.K.«hs».name).getInt?.isOk)) then throw "invalid or unclassified tariff subheading"
  if (record.getObjVal? TaxKernel.K.«sub».name).isOk && (!(record.getObjValD TaxKernel.K.«sub».name).getStr?.isOk || (!(TaxKernel.K.«sub».str record).isEmpty && stated.isNone)) then throw "unclassified product subtype"
  if let some fromCode := coded then
    if let some fromFacts := stated then
      if fromCode != fromFacts then throw "product subtype conflicts with tariff subheading"
  let some good := coded.orElse (fun _ => stated) | throw "other malt beer, whisky in containers up to two litres or other tobacco cigarettes not identified"
  if spend.good != .other && spend.good != good then throw "basket good conflicts with the national tariff subheading"
  let .ok volume := (record.getObjValD TaxKernel.K.«quantity».name).getInt? | throw "whole quantity in thousandths of the canonical product unit required"
  if volume < 0 then throw "product quantity cannot be negative"
  let notice := if earlier then "GN 27/2024 (GG 8327)" else "GN 97/2025 (GG 8634)"
  let (item, name, rate) := if good == .beer then ("104.10.20 (2203.00.90)", "Excise duty on other malt beer", if earlier then 13589 else 14507)
    else if good == .spirits then ("104.23.05 (2208.30.10)", "Excise duty on whisky, containers not exceeding two litres", if earlier then 27439 else 29291)
    else ("104.30.07 (2402.20.90)", "Excise duty on other tobacco cigarettes", if earlier then 1089 else 1140)
  let due ← if good == .cigarettes then pure (volume * rate / 1000000) else do
    let .ok strength := (record.getObjValD TaxKernel.K.«abvBp».name).getInt? | throw "measured strength required for duty per litre of absolute alcohol"
    if strength <= 0 || strength > 10000 then throw "alcohol strength must be positive and no greater than 100 percent"
    pure (volume * strength * rate / 1000000000)
  return charge .excise name volume id (fun _ => due) (event := good.name) (bearer := .consumer)
    (statute := s!"Customs and Excise Act 20/1998 ss. 1, 51(1), 54(1); Schedule 1 Part 2A {item}; {notice}; gross duty at entry {date}")

def hasProduct (input : CanonGlobal) : Bool :=
  let raw := (TaxKernel.K.«consumption».arr input.raw).toList
  input.consumption.zipIdx.any fun (spend, index) =>
    let record := raw.getD index Json.null
    wineLine spend record || otherLine spend record

def calculate (input : CanonGlobal) (rows : List ExciseRule) : List Charge × List String := Id.run do
  let raw := (TaxKernel.K.«consumption».arr input.raw).toList
  let mut charges := []
  let mut notes := []
  for ((spend, extra), index) in (consumptionX input).zipIdx do
    if wineLine spend (raw.getD index Json.null) then
      match result input.year (raw.getD index Json.null) extra with
      | .ok line => charges := line :: charges
      | .error issue => notes := s!"5121 wine, basket item {index + 1}: {issue}; gross duty not computed (Act 20/1998 s. 51(1))" :: notes
    else if otherLine spend (raw.getD index Json.null) then
      match otherDuty input.year spend (raw.getD index Json.null) extra with
      | .ok line => charges := line :: charges
      | .error issue => notes := s!"5121 domestic excise, basket item {index + 1}: {issue}; gross duty not computed (Act 20/1998 s. 51(1))" :: notes
    else
      for rule in rows do
        if rule.appliesTo input.year spend extra then charges := rule.toCharge input.year spend extra :: charges
  return (charges.reverse, notes.reverse)

def applyFamily (rows : List ExciseRule) (original : Family) : Family :=
  if (original.id != some NaGlobal.FamilyIds.fam5121ExciseDutiesSacuCommonExciseTarif) then original else
    { original with run := fun args input previous =>
        if (hasProduct input) then (calculate input rows).1 else original.run args input previous }

def model (original : GlobalModel) (rows : List ExciseRule) : GlobalModel :=
  { original with families := original.families.map (applyFamily rows), unsupported := fun args input =>
      let previous := original.unsupported args input
      if !(hasProduct input) then previous else
        (previous.filter fun note => !note.startsWith "grade B: the Namibian Government Notices amending Schedule 1 Part 2") ++ (calculate input []).2 }

def dated (models : DatedModel) : DatedModel :=
  { base := model models.base NaGlobal.accisesD, years := models.years.map fun entry => if (toString entry.year) == "2026" then model entry NaGlobal.Y2026.accisesD26 else entry }

end NaGlobal.WineDuty
