import RwGlobal.Sub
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
    [RwGlobal.RwSub.unstated, RwGlobal.RwSub.«water», RwGlobal.RwSub.«plainWater», RwGlobal.RwSub.«mineralWater», RwGlobal.RwSub.«aeratedWater», RwGlobal.RwSub.«sparklingWater», RwGlobal.RwSub.«sodaWater»].contains (RwGlobal.RwSub.ofText facts.sub) &&
    (productHS raw).any (["220110", "22011000", "220190", "22019000"].contains ·)

private def sodaPrice (entity : CanonGlobal) (spend : Spend) (facts : SpendX) (raw : Json) : Except String Int := do
  if ![RwGlobal.RwSub.«soda», RwGlobal.RwSub.«lemonade»].contains (RwGlobal.RwSub.ofText facts.sub) then
    throw "non-alcoholic product class or juice composition not established"
  if (raw.getObjVal? TaxKernel.K.«hs».name).isOk && !(productHS raw).any (["220210", "22021000"].contains ·) then
    throw "product description and tariff classification do not establish ordinary soda or lemonade"
  if !absentOrZero raw "abvBp" then throw "non-alcoholic product class not established"
  if RwGlobal.RwSub.ofText facts.sub == RwGlobal.RwSub.«soda» && !(raw.getObjVal? TaxKernel.K.«hs».name).isOk && facts.sugarMg100ml <= 0 then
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


/-! Rates and amounts of Law n° 011/2025 of 27/05/2025 establishing the excise duty (annex; art. 19 in force on
publication, OG of 29/05/2025), held as law/fetch/excise2025.txt (amategeko.gov.rw document 10055, sha256 9c287ec4...),
and of Law n° 050/2023 (before 29 May 2025). -/
def inForceY : Nat := 2025
def inForceM : Nat := 5
def inForceD : Nat := 29
def petrolPerLitre : Int := 183
def gasOilPerLitre : Int := 150
def sodaPct : Int := 39
def cigPct : Int := 36
def cigPerPack : Int := 230
def cigPerPackPrev : Int := 130
def beerLocalPct : Int := 40
def beerOtherPct : Int := 65
def beerLocalPctPrev : Int := 30
def beerOtherPctPrev : Int := 60
def wineLocalPct : Int := 40
def wineLocalPctPrev : Int := 30
def wineOtherPct : Int := 70
def spiritsLocalPct : Int := 60
def spiritsOtherPct : Int := 70
def wineLitreCap : Int := 40000
def spiritsLitreCap : Int := 150000

-- provenance: statute (Law 011/2025 annex items 17-18: "Premium (excluding benzene) FRW 183/litre"; "Gas oil FRW 150/litre")
theorem fuel_rates_law011 : petrolPerLitre = 183 ∧ gasOilPerLitre = 150 := by decide
-- provenance: statute (Law 011/2025 annex items 2-4: "Lemonades, sodas and other juices 39%")
theorem soda_rate_law011 : sodaPct = 39 := by decide
-- provenance: statute (Law 011/2025 annex item 13: "Cigarettes 36% of retail price tax inclusive of a pack of 20 rods plus Frw 230 per pack")
theorem cig_rates_law011 : cigPct = 36 ∧ cigPerPack = 230 := by decide
-- provenance: statute (Law 011/2025 annex items 5-6: "Beer whose local raw material content, excluding water, is at least 70% ... 40%"; "Other beers 65%")
theorem beer_rates_law011 : beerLocalPct = 40 ∧ beerOtherPct = 65 := by decide
-- provenance: statute (Law 011/2025 annex items 7-8: "Wine whose local raw material content ... 40%"; "Other wines 70% of the value of a litre not exceeding FRW 40,000")
theorem wine_rates_law011 : wineLocalPct = 40 ∧ wineOtherPct = 70 ∧ wineLitreCap = 40000 := by decide
-- provenance: statute (Law 011/2025 annex items 9-10: "Brandies, liquors and whiskies whose local raw material content ... 60%"; "Other brandies, liquors and whiskies 70% of the value of a litre not exceeding FRW 150,000")
theorem spirits_rates_law011 : spiritsLocalPct = 60 ∧ spiritsOtherPct = 70 ∧ spiritsLitreCap = 150000 := by decide
-- provenance: statute (Law 011/2025 art. 19: "This Law comes into force on the date of its publication in the Official Gazette"; publication date 29/05/2025 as recorded in the model's statute string, Kigali signature 27/05/2025)
theorem inForce_law011 : (inForceY, inForceM, inForceD) = (2025, 5, 29) := by decide
-- provenance: statute (Law 050/2023, repealed by Law 011/2025 art. 18; 2025 dates before 29 May only; values as modelled by the prior owner, text of Law 050/2023 not held: pin only, no 2026 effect)
theorem prev_rates_law050 : cigPerPackPrev = 130 ∧ beerLocalPctPrev = 30 ∧ beerOtherPctPrev = 60 ∧ wineLocalPctPrev = 30 := by decide

private def datedRate (year : Nat) (date : String) : Option Bool := do
  let [ys, ms, ds] := date.splitOn "-" | none
  guard (ys.length == 4 && ms.length == 2 && ds.length == 2)
  let (releaseYear, month, day) ← isoYmd? date
  guard (releaseYear == year && (year == 2025 || year == 2026))
  return dayOrd releaseYear month day >= dayOrd inForceY inForceM inForceD

private def duty (entity : CanonGlobal) (spend : Spend) (facts : SpendX) (raw : Json) : Except String (Int × Int × String) := do
  if let .ok given := raw.getObjVal? TaxKernel.K.«date».name then
    if given.getStr?.isOk == false then throw "invalid release date"
  if let .ok given := raw.getObjVal? TaxKernel.K.«imported».name then
    if given.getBool?.isOk == false then throw "invalid origin"
  let some current := datedRate entity.year facts.date.text | throw "release date missing, invalid or outside the selected year"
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
  let localRaw := RwGlobal.RwSub.ofText facts.sub == RwGlobal.RwSub.«local70StatutoryValue»
  let producer := RwGlobal.RwSub.ofText facts.sub == RwGlobal.RwSub.«statutoryExciseValue»
  let retail := RwGlobal.RwSub.ofText facts.sub == RwGlobal.RwSub.«retailPrice20Pack»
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
    return (spend.amount, divR .down (spend.quantity * (if spend.good == .petrol then petrolPerLitre else gasOilPerLitre)) 1000, statute)
  if amount? != some spend.amount then throw "statutory price not supplied as a whole-franc amount"
  if spend.good == .nonAlcoholic then
    let price ← sodaPrice entity spend facts raw
    return (price, divR .down (price * sodaPct) 100, statute)
  if retail && spend.good == .cigarettes then
    if spend.quantity <= 0 || spend.quantity % 20000 != 0 then throw "complete 20-stick packs not established"
    return (spend.amount, divR .down (spend.amount * cigPct) 100 + spend.quantity / 20000 * (if current then cigPerPack else cigPerPackPrev), statute)
  if !(localRaw || producer) then
    if ([.beer, .wine, .spirits] : List Good).contains spend.good then
      throw "drink category and producer price basis not established by a retail amount"
    throw "product and statutory basis do not match"
  let percent ← match spend.good with
    | .beer => pure (if current then (if localRaw then beerLocalPct else beerOtherPct) else (if localRaw then beerLocalPctPrev else beerOtherPctPrev))
    | .wine => do
      wineTariff raw current localRaw
      pure (if localRaw then (if current then wineLocalPct else wineLocalPctPrev) else wineOtherPct)
    | .spirits => pure (if localRaw then spiritsLocalPct else spiritsOtherPct)
    | _ => throw "product and statutory basis do not match"
  let price ← producerPrice raw spend.amount
  if !localRaw && (spend.good == .wine || spend.good == .spirits) then
    let limit := if spend.good == .wine then wineLitreCap else spiritsLitreCap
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

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): a declared-excise charge carries the declared-facts tax or the name of one of the
ordinary rules (`charges` is private; the 2026 plan's vacuity theorem reads this). -/
theorem charges_tax (ordinary : List R4.Exc) (entity : CanonGlobal) :
    ∀ c ∈ charges ordinary entity, c.tax = "Excise: declared statutory facts" ∨ ∃ e ∈ ordinary, c.tax = e.name := by
  intro c hc
  simp only [charges, List.mem_flatMap] at hc
  obtain ⟨⟨⟨spend, facts⟩, raw⟩, _, hc⟩ := hc
  split at hc
  · simp at hc
  · split at hc
    · simp only [R4.exciseCharges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_singleton] at hc
      obtain ⟨s, _, e, ⟨he, _⟩, rfl⟩ := hc
      exact Or.inr ⟨e, he, rfl⟩
    · split at hc
      · simp only [List.mem_singleton] at hc; subst hc; exact Or.inl rfl
      · simp at hc

/-! Exact-value pins (O5D, 13 Dec 2026). Rates from Law 011/2025 annex (in force 29 May 2025; held in
law/fetch/excise2025.txt) and Law 050/2023 for earlier releases. Quantities are thousandths of a litre / stick. -/
private def pinE (y : Nat) : CanonGlobal := { id := "pin", year := y, household := default }
private def pinD (e : CanonGlobal) (g : Good) (amt q : Int) (sub date : String) (raw : List (String × Json)) : Option Int :=
  match duty e { good := g, amount := amt, quantity := q } { date := DateIn.ofString date, sub := sub } (Json.mkObj raw) with
  | .ok (_, d, _) => some d
  | .error _ => none
private def amt (n : Int) : List (String × Json) := [("amount", toJson n)]

-- provenance: statute (Law 011/2025 annex, petrol 183 Frw/litre): 12,345.678 l; 12,345,678 × 183 = 2,259,259,074; ÷1000 down = 2,259,259
#guard pinD (pinE 2026) .petrol 1000 12345678 "statutoryExciseValue" "2026-03-10" [] == some 2259259
-- provenance: statute (Law 011/2025 annex, gas oil 150 Frw/litre): 12,345,678 × 150 = 1,851,851,700; ÷1000 = 1,851,851
#guard pinD (pinE 2026) .diesel 1000 12345678 "statutoryExciseValue" "2026-03-10" [] == some 1851851
-- provenance: statute (Law 011/2025 annex, cigarettes 36 % + 230 Frw per 20-pack): 34,567 × 36 = 1,244,412 ÷100 = 12,444; 3 packs × 230 = 690; total 13,134
#guard pinD (pinE 2026) .cigarettes 34567 60000 "retailPrice20Pack" "2026-03-10" (amt 34567) == some 13134
-- provenance: statute (Law 011/2025 in force 29 May 2025, release on that day): 12,444 + 690 = 13,134
#guard pinD (pinE 2025) .cigarettes 34567 60000 "retailPrice20Pack" "2025-05-29" (amt 34567) == some 13134
-- provenance: statute (Law 050/2023, release 28 May 2025: 130 Frw per pack): 12,444 + 3 × 130 = 12,834
#guard pinD (pinE 2025) .cigarettes 34567 60000 "retailPrice20Pack" "2025-05-28" (amt 34567) == some 12834
-- provenance: statute (per 20-stick pack: 50,000 thousandths = 2.5 packs is not complete packs)
#guard pinD (pinE 2026) .cigarettes 34567 50000 "retailPrice20Pack" "2026-03-10" (amt 34567) == none
-- provenance: statute (Law 011/2025 annex, local beer 40 %): 98,765 × 40 = 3,950,600 ÷100 = 39,506
#guard pinD (pinE 2026) .beer 98765 1000 "local70StatutoryValue" "2026-03-10" (amt 98765) == some 39506
-- provenance: statute (Law 011/2025 annex, other beer 65 %): 98,765 × 65 = 6,419,725 ÷100 = 64,197
#guard pinD (pinE 2026) .beer 98765 1000 "statutoryExciseValue" "2026-03-10" (amt 98765) == some 64197
-- provenance: statute (Law 050/2023, local beer 30 %): 98,765 × 30 = 2,962,950 ÷100 = 29,629
#guard pinD (pinE 2025) .beer 98765 1000 "local70StatutoryValue" "2025-01-15" (amt 98765) == some 29629
-- provenance: statute (Law 050/2023, other beer 60 %): 98,765 × 60 = 5,925,900 ÷100 = 59,259
#guard pinD (pinE 2025) .beer 98765 1000 "statutoryExciseValue" "2025-01-15" (amt 98765) == some 59259
-- provenance: statute (Law 011/2025 annex, local wine 40 %): 39,506
#guard pinD (pinE 2026) .wine 98765 1000 "local70StatutoryValue" "2026-03-10" (amt 98765) == some 39506
-- provenance: statute (Law 050/2023, local wine 30 %): 29,629
#guard pinD (pinE 2025) .wine 98765 1000 "local70StatutoryValue" "2025-01-15" (amt 98765) == some 29629
-- provenance: statute (Law 011/2025 annex, other wine 70 % up to 40,000 Frw/litre): 40,000 × 70 ÷100 = 28,000 at the cap
#guard pinD (pinE 2026) .wine 40000 1000 "statutoryExciseValue" "2026-03-10" (amt 40000) == some 28000
-- provenance: statute (above 40,000 Frw per litre the modelled range ends)
#guard pinD (pinE 2026) .wine 40001 1000 "statutoryExciseValue" "2026-03-10" (amt 40001) == none
-- provenance: statute (Law 011/2025 annex, local spirits 60 %): 98,765 × 60 ÷100 = 59,259
#guard pinD (pinE 2026) .spirits 98765 1000 "local70StatutoryValue" "2026-03-10" (amt 98765) == some 59259
-- provenance: statute (Law 011/2025 annex, other spirits 70 % up to 150,000 Frw/litre): 150,000 × 70 ÷100 = 105,000
#guard pinD (pinE 2026) .spirits 150000 1000 "statutoryExciseValue" "2026-03-10" (amt 150000) == some 105000
-- provenance: statute (above 150,000 Frw per litre the modelled range ends)
#guard pinD (pinE 2026) .spirits 150001 1000 "statutoryExciseValue" "2026-03-10" (amt 150001) == none
-- provenance: statute (Law 011/2025 annex, other spirits 70 %): 98,765 × 70 = 6,913,550 ÷100 = 69,135
#guard pinD (pinE 2026) .spirits 98765 1000 "statutoryExciseValue" "2026-03-10" (amt 98765) == some 69135
-- provenance: statute (Law 011/2025 annex, soda 39 % of manufacturer's value): 43,210 × 39 = 1,685,190 ÷100 = 16,851
#guard pinD (pinE 2026) .nonAlcoholic 50000 1000 "soda" "2026-03-10"
  (amt 50000 ++ [("exFactoryValue", toJson (43210 : Int)), ("origin", toJson "RW"), ("hs", toJson "22021000")]) == some 16851
-- provenance: property (a 10-digit national line extends the 8-digit heading; 9 digits do not)
#guard matchesTariff "2710122000" ["27101220"] && !matchesTariff "271012200" ["27101220"]

end RwGlobal.DeclaredExcise
