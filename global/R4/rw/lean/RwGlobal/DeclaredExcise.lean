import TaxKernel.Global2
import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace RwGlobal.DeclaredExcise
open Lean TaxKernel TaxKernel.Global

private def hasProducerPrice (raw : Json) : Bool :=
  (raw.getObjVal? TaxKernel.K.«exFactoryValue».name).isOk || (raw.getObjVal? TaxKernel.K.«manufacturerValue».name).isOk

private def producerPrice (raw : Json) (legacy : Int) : Except String Int := do
  if let .ok related := raw.getObjVal? TaxKernel.K.«relatedParty».name then
    if related.getBool?.toOption != some false then throw "arm's-length wholesale valuation not established"
  if !hasProducerPrice raw then return legacy
  let mut price : Option Int := none
  for key in ["exFactoryValue", "manufacturerValue"] do
    if let .ok value := raw.getObjVal? key then
      let some amount := value.getInt?.toOption | throw "manufacturer's selling value is not a whole-franc amount"
      if amount < 0 then throw "negative manufacturer's selling value"
      if price.isSome && price != some amount then throw "conflicting manufacturer's selling values"
      price := some amount
  return price.getD legacy

private def productHS (raw : Json) : Option String := do
  let value ← (raw.getObjVal? TaxKernel.K.«hs».name).toOption
  let text ← value.getStr?.toOption <|> (value.getNat?.toOption.map toString)
  hsNormalize text

private def matchesTariff (hs : String) (codes : List String) : Bool :=
  codes.any fun code => hs == code || (hs.length == 6 && hs ++ "00" == code) ||
    (hs.length == 10 && hs.startsWith code)

private def wineTariff (raw : Json) (current localRaw : Bool) : Except String Unit := do
  let supplied := (raw.getObjVal? TaxKernel.K.«hs».name).isOk
  let earlierClear := ["22041000", "22051000", "22059000"]
  let parsed := productHS raw
  if !current && !localRaw then
    if !parsed.any (matchesTariff · earlierClear) then
      throw "earlier other-wine heading and grape-must exclusion not established"
  else if supplied then
    let some hs := parsed | throw "invalid wine tariff classification"
    if current && !matchesTariff hs (earlierClear ++ ["22042100", "22042200", "22042900"]) then
      throw "wine tariff classification does not establish a listed wine"
    if !current && (matchesTariff hs ["22043000"] ||
        !(["2204", "2205", "2206"].any (hs.startsWith ·))) then
      throw "wine description and tariff classification conflict or remain unresolved"

private def absentOrZero (raw : Json) (key : String) : Bool :=
  (raw.getObjVal? key).toOption.all (fun amount => amount.getInt?.toOption == some 0)

private def plainWater (spend : Spend) (facts : SpendX) (raw : Json) : Bool :=
  spend.good == .nonAlcoholic &&
    absentOrZero raw "abvBp" && absentOrZero raw "sugarMg100ml" &&
    (raw.getObjVal? TaxKernel.K.«sub».name).toOption.all (fun value => value.getStr?.isOk) &&
    ["", "water", "plainWater", "mineralWater", "aeratedWater", "sparklingWater", "sodaWater"].contains facts.sub &&
    (productHS raw).any (["220110", "22011000", "220190", "22019000"].contains ·)

private def sodaPrice (entity : CanonGlobal) (spend : Spend) (facts : SpendX) (raw : Json) : Except String Int := do
  if !["soda", "lemonade"].contains facts.sub then
    throw "non-alcoholic product class or juice composition not established"
  if (raw.getObjVal? TaxKernel.K.«hs».name).isOk && !(productHS raw).any (["220210", "22021000"].contains ·) then
    throw "product description and tariff classification do not establish ordinary soda or lemonade"
  if !absentOrZero raw "abvBp" then throw "non-alcoholic product class not established"
  if facts.sub == "soda" && !(raw.getObjVal? TaxKernel.K.«hs».name).isOk && facts.sugarMg100ml <= 0 then
    throw "sweetened or flavoured soda not distinguished from plain aerated water"
  let origin := (raw.getObjVal? TaxKernel.K.«origin».name >>= Json.getStr?).toOption.map normOrigin
  if origin.isNone && (raw.getObjVal? TaxKernel.K.«imported».name >>= Json.getBool?).toOption != some false &&
      !(strList entity.raw "localGoods").contains spend.good.name then throw "domestic origin not established"
  if !hasProducerPrice raw then throw "manufacturer's selling value not supplied; retail price is not the statutory base"
  return ← producerPrice raw spend.amount

private def classified (spend : Spend) (sub : String) : Bool :=
  ([.nonAlcoholic, .beer, .wine, .spirits] : List Good).contains spend.good ||
  ["local70StatutoryValue", "statutoryExciseValue", "retailPrice20Pack"].contains sub ||
    (!sub.isEmpty && ([.cigarettes, .petrol, .diesel] : List Good).contains spend.good)

private def datedRate (year : Nat) (date : String) : Option Bool := do
  let [ys, ms, ds] := date.splitOn "-" | none
  guard (ys.length == 4 && ms.length == 2 && ds.length == 2)
  let (releaseYear, month, day) ← isoYmd? date
  guard (releaseYear == year && (year == 2025 || year == 2026))
  return dayOrd releaseYear month day >= dayOrd 2025 5 29

private def duty (entity : CanonGlobal) (spend : Spend) (facts : SpendX) (raw : Json) : Except String (Int × Int × String) := do
  if let .ok given := raw.getObjVal? TaxKernel.K.«date».name then
    if given.getStr?.isOk == false then throw "invalid release date"
  if let .ok given := raw.getObjVal? TaxKernel.K.«imported».name then
    if given.getBool?.isOk == false then throw "invalid origin"
  let some current := datedRate entity.year facts.date | throw "release date missing, invalid or outside the selected year"
  if facts.imported then throw "import customs base not modelled"
  if TaxKernel.K.«export».bool raw || TaxKernel.K.«exported».bool raw then throw "export is outside taxable domestic clearance"
  if (strList entity.raw "importedGoods").contains spend.good.name then throw "import customs base not modelled"
  if let .ok origin := raw.getObjVal? TaxKernel.K.«origin».name then
    if !(origin.getStr?.toOption.map normOrigin).any (["RW", "domestic"].contains ·) then throw "domestic origin not established for the manufacturer’s value"
  for key in ["export", "exported"] do
    if let .ok flag := raw.getObjVal? key then
      if flag.getBool?.toOption != some false then throw "domestic release not established by export status"
  for key in ["dutyFree", "charitableRecipient", "manufacturedForExport"] do
    if let .ok flag := raw.getObjVal? key then
      if flag.getBool?.toOption != some false then throw "ordinary domestic release not established: special destination"
  let statute := if current then "Law 011/2025 arts. 4–7, 18–19 and annex (published 29 May 2025)"
    else "Law 050/2023 arts. 4–7 (before 29 May 2025)"
  let localRaw := facts.sub == "local70StatutoryValue"
  let producer := facts.sub == "statutoryExciseValue"
  let retail := facts.sub == "retailPrice20Pack"
  if spend.amount < 0 || spend.quantity < 0 then throw "negative declared value or quantity"
  let amount? := (raw.getObjVal? TaxKernel.K.«amount».name >>= Json.getInt?).toOption
  if let .ok given := raw.getObjVal? TaxKernel.K.«quantity».name then
    if given.getInt?.toOption != some spend.quantity then throw "invalid physical quantity"
  if producer && (spend.good == .petrol || spend.good == .diesel) then
    if (raw.getObjVal? TaxKernel.K.«hs».name).isOk then
      let codes := if spend.good == .petrol then ["27101220"]
        else if current then ["27101931"] else ["27101931", "27101939"]
      if !(productHS raw).any (matchesTariff · codes) then
        throw "fuel tariff classification does not establish the declared product"
    if spend.quantity <= 0 then throw "litre quantity missing or nonpositive"
    return (spend.amount, divR .down (spend.quantity * (if spend.good == .petrol then 183 else 150)) 1000, statute)
  if amount? != some spend.amount then throw "statutory price not supplied as a whole-franc amount"
  if spend.good == .nonAlcoholic then
    let price ← sodaPrice entity spend facts raw
    return (price, divR .down (price * 39) 100, statute)
  if retail && spend.good == .cigarettes then
    if spend.quantity <= 0 || spend.quantity % 20000 != 0 then throw "complete 20-stick packs not established"
    return (spend.amount, divR .down (spend.amount * 36) 100 + spend.quantity / 20000 * (if current then 230 else 130), statute)
  if !(localRaw || producer) then
    if ([.beer, .wine, .spirits] : List Good).contains spend.good then
      throw "drink category and producer price basis not established by a retail amount"
    throw "product and statutory basis do not match"
  let percent ← match spend.good with
    | .beer => pure (if current then (if localRaw then 40 else 65) else (if localRaw then 30 else 60))
    | .wine => do
      wineTariff raw current localRaw
      pure (if localRaw then (if current then 40 else 30) else 70)
    | .spirits => pure (if localRaw then 60 else 70)
    | _ => throw "product and statutory basis do not match"
  let price ← producerPrice raw spend.amount
  if !localRaw && (spend.good == .wine || spend.good == .spirits) then
    let limit := if spend.good == .wine then 40000 else 150000
    if spend.quantity <= 0 || price * 1000 > spend.quantity * limit then
      throw "litre quantity missing or price above the modelled statutory range"
  return (price, divR .down (price * percent) 100, statute)

private def lines (entity : CanonGlobal) :=
  let raw := TaxKernel.K.«consumption».arr entity.raw
  (consumptionX entity).zipIdx.map fun (line, idx) => (line, raw[idx]?.getD Json.null)

private def charges (ordinary : List R4.Exc) (entity : CanonGlobal) : List Charge :=
  (lines entity).flatMap fun ((spend, facts), raw) =>
    if plainWater spend facts raw then []
    else if !classified spend facts.sub then R4.exciseCharges ordinary [spend] (strList entity.raw "importedGoods")
    else match duty entity spend facts raw with
      | .ok (base, due, statute) => [charge .excise "Excise: declared statutory facts" base id (fun _ => due)
          (event := "taxable release") (bearer := .consumer) (statute := statute)]
      | .error _ => []

def family (ordinary : List R4.Exc) : Family :=
  { (R4.exciseFamily "Excise duty" ordinary) with run := fun _ entity _ => charges ordinary entity }

def notes (entity : CanonGlobal) : List String :=
  (lines entity).zipIdx.filterMap fun (((spend, facts), raw), idx) =>
    if plainWater spend facts raw || !classified spend facts.sub then none else
      match duty entity spend facts raw with
      | .error reason => some s!"Excise: consumption[{idx}] {spend.good.name}: {reason}"
      | .ok _ => none

end RwGlobal.DeclaredExcise
