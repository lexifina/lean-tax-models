import LiGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# LI 2025: Mehrwertsteuer (5111); excises not modelled in this pass

Source: MWSTG, gesetze.li (Lilex, Rechtsdienst der Regierung, official) consolidated PDF "Fassung: 01.01.2025" (`gesetze.li/konso/pdf/2009330000?version=22`, valid 01.01.2025-31.12.2025; `li/law/mwstg_fassung20250101.pdf`); sha256 in `law/SHA256SUMS`.
* Art. 25: "1) Die Steuer beträgt 8,1 % (Normalsatz) ... 2) Der reduzierte Steuersatz von 2,6 % findet Anwendung: a) auf der Lieferung folgender Gegenstände: 1. Wasser in Leitungen, 2. Lebensmittel ... mit Ausnahme alkoholischer Getränke, ... 8. Medikamente, 9. Zeitungen, Zeitschriften, Bücher ... 3) Für Lebensmittel, die im Rahmen von gastgewerblichen Leistungen abgegeben werden, gilt der Normalsatz. ... 4) Die Steuer auf Beherbergungsleistungen beträgt 3,8 % (Sondersatz)."
* Art. 10 Abs. 2: "Von der Steuerpflicht ist befreit, wer: a) innerhalb eines Jahres im In- und Ausland weniger als 100 000 Franken Umsatz aus Leistungen erzielt, die nicht nach Art. 21 Abs. 2 von der Steuer ausgenommen sind"

MWSTG Arts. 11(1), 14(4)-(5), 18(1), 36(1)-(2), versions 22 (2025) and 24 (2026): "hat das Recht, auf die Befreiung von der Steuerpflicht zu verzichten". An active VAT registration at the supply date includes an effective waiver. Ordinary effective accounting on domestic supplies; not an application for registration.
-/

namespace LiGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Mehrwertsteuer", standard := 810, reduced := 260, reduced2 := 380, threshold := 100000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .food | .nonAlcoholic | .water | .medicines | .books | .newspapers => .reduced
      | .hotels => .reduced2
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Mehrwertsteuergesetz (MWSTG, LGBl. 2009 Nr. 330) Art. 25 Abs. 1 (8,1 %), Abs. 2 (2,6 %), Abs. 3 (gastgewerbliche Leistungen Normalsatz), Abs. 4 (3,8 %); Art. 10 Abs. 2 Bst. a (100 000 Franken); Art. 21 (ausgenommene Leistungen)"

def businessVat (company : Company) (registeredAtSupply : Bool) : Charge :=
  if registeredAtSupply && decide (company.turnover ≤ vat.threshold) then
    let inputCredit := divR .down (vat.inputTax company.inputs * vat.proRataBp company.sales) BP
    charge .vat vat.name (isum (company.sales.map (·.net))) id (fun _ => vat.outputTax company.sales - inputCredit)
      (eventTag := some .supplies) (bearer := .consumer)
      (statute := vatStatute ++ "; MWSTG Art. 11, 14, 18 und 36 (bestehende Registrierung; effektive Abrechnung)")
  else vat.businessCharge company vatStatute

private def monthlyHygiene (product : Lean.Json) : Bool :=
  let kinds := ["menstrualHygieneProducts", "menstrualTampons", "menstrualPads"]
  let label := TaxKernel.K.«good».str product
  kinds.contains label || (label == "other" && kinds.contains (TaxKernel.K.«sub».str product))

private def plantLabel (record : Lean.Json) : String :=
  let label := TaxKernel.K.«good».str record
  if label == "other" then TaxKernel.K.«sub».str record else label

private def unresolvedPlant (record : Lean.Json) : Bool :=
  ["flowers", "plants", "flowerBouquet", "floralArrangement", "floralWreath"].contains (plantLabel record)

private def plantDelivery (record : Lean.Json) : Bool :=
  let names := ["cutFlowers", "livePlants", "plantCuttings", "plantGrafts", "plantingBulbs", "plantingTubers", "sowingSeeds", "cutBranches",
    "cutFlowerBouquet", "cutFlowerWreath", "cutFlowerArrangement"]
  names.contains (plantLabel record)

private def domesticPlace (value : Lean.Json) (sharedArea : Bool) : Bool :=
  [Lean.Json.null, .str "LI"].contains value || (sharedArea && value == .str "CH")

private def plantScope (record : Lean.Json) (sharedArea : Bool := false) : Except String Unit := do
  let neutral := fun key => [Lean.Json.null, .bool false].contains (record.getObjValD key)
  if !["placeOfSupply", "supplyCountry", "supplierCountry"].all (fun key => domesticPlace (record.getObjValD key) sharedArea) ||
      !["export", "exported", "imported", "reverseCharge", "serviceOnly", "artificial", "ownProduction"].all neutral ||
      ![Lean.Json.null, .bool true].contains (record.getObjValD TaxKernel.K.«supplierVatLiable».name) ||
      (["farmer", "forester", "horticulturalGrower"].contains (TaxKernel.K.«supplierActivity».str record) && record.getObjValD TaxKernel.K.«ownProduction».name != .bool false) then
    throw "5111 Art. 18, 21 und 25: ordinary domestic retail delivery of the stated plant goods not established"
  let combined := record.getObjValD TaxKernel.K.«combinedWithStandardService».name
  let separate := record.getObjValD TaxKernel.K.«separatelyInvoiced».name
  let amount := record.getObjValD TaxKernel.K.«separatelyInvoicedPlantAmount».name
  let combinedProblem := "5111 Art. 19 und 25 Abs. 2 Bst. a Ziff. 5: separate invoicing and the price of the plant goods not established"
  let inconsistent := "5111 Art. 19 und 25: inconsistent consideration or combined plant delivery"
  if ![Lean.Json.null, .bool false, .bool true].contains combined || ![Lean.Json.null, .bool false, .bool true].contains separate then throw inconsistent
  if combined == .bool true && (separate != .bool true || amount == .null) then throw combinedProblem
  if amount != .null then
    let reason := if combined == .bool true then combinedProblem else inconsistent
    let some part := amount.getNat?.toOption | throw reason
    let values := [record.getObjValD TaxKernel.K.«amount».name, record.getObjValD TaxKernel.K.«net».name].filter (· != .null)
    if separate == .bool false || values.length != 1 || values.head?.bind (fun value => value.getNat?.toOption) != some part then throw reason

private def retailPlantAt (sharedArea : Bool) (record : Lean.Json) : Bool := plantDelivery record && (plantScope record sharedArea).isOk

private def retailPlant (record : Lean.Json) : Bool := retailPlantAt false record

private def reducedProduct (record : Lean.Json) : Bool := monthlyHygiene record || retailPlant record

private def plantStatute : String := "; Art. 25 Abs. 2 Bst. a Ziff. 5: Lieferung der bezeichneten Pflanzen und Schnittblumen (2,6 %)"

private def byProduct {α : Type} (items : List α) (raw : Array Lean.Json) (sharedArea : Bool := false) : List α × List α :=
  let (reduced, ordinary) := items.zipIdx.partition fun (_, index) =>
    let record := raw[index]?.getD .null
    monthlyHygiene record || retailPlantAt sharedArea record
  (reduced.map Prod.fst, ordinary.map Prod.fst)

private def productVat : Vat := { vat with classOf := fun _ => .reduced }

-- provenance: property (well-formedness of the parameter record)
private theorem productVat_valid : TaxKernel.Global.Vat.wf productVat = true := by decide

private def productCharge (ordinary : Charge) (items : Array Lean.Json) (amount : Int) (sharedArea : Bool := false) : Charge :=
  let statute := ordinary.statute ++ (if items.any monthlyHygiene then "; Art. 25 Abs. 2 Bst. a Ziff. 10: Produkte für die Monatshygiene (2,6 %)" else "") ++ (if items.any (retailPlantAt sharedArea) then plantStatute else "")
  charge .vat ordinary.tax ordinary.base id (fun _ => amount) (event := ordinary.event) (bearer := ordinary.bearer) (statute := statute)

private def basketVat (g : CanonGlobal) : Charge :=
  let ordinary := vat.basketCharge g.consumption vatStatute
  let (products, others) := byProduct g.consumption (TaxKernel.K.«consumption».arr g.raw) true
  if products.isEmpty then ordinary else productCharge ordinary (TaxKernel.K.«consumption».arr g.raw) (productVat.basket products + vat.basket others) true

private def mealFact (good : Good) (raw : Lean.Json) : Bool :=
  let kind := TaxKernel.K.«sub».str raw
  ([Good.food, .nonAlcoholic, .restaurants, .water].contains good &&
    ["mealServedAtCustomer", "mealPreparedAtCustomer", "suppliedForOnSiteConsumptionWithFacilities",
     "takeawayFood", "deliveredFood", "foodFromVendingMachine", "breakfastSuppliedWithAccommodation"].contains kind) ||
    (good == .hotels && kind == "breakfastSuppliedWithAccommodation")

private def mealClass (good : Good) (raw : Lean.Json) (sharedArea : Bool := false) : Except String Good := do
  if unresolvedPlant raw then throw "5111 Art. 25 Abs. 2 Bst. a Ziff. 5: living or cut plant goods and nature of the delivery not established"
  if plantDelivery raw then plantScope raw sharedArea
  if !mealFact good raw then return good
  if ["placeOfSupply", "supplyCountry"].any (fun key => !domesticPlace (raw.getObjValD key) sharedArea) ||
      ["export", "exported", "reverseCharge", "imported"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key)) then
    throw "5111 Art. 25: domestic place and treatment of food service not established"
  let kind := TaxKernel.K.«sub».str raw
  if raw.getObjValD TaxKernel.K.«alcoholic».name == .bool true && kind != "breakfastSuppliedWithAccommodation" then return .restaurants
  if ![Lean.Json.null, .bool false].contains (raw.getObjValD TaxKernel.K.«alcoholic».name) then
    throw "5111 Art. 25: alcoholic component and breakfast allocation not established"
  match kind with
  | "takeawayFood" | "deliveredFood" =>
    match raw.getObjValD TaxKernel.K.«serviceSeparationEstablished».name with
    | .bool true => return .food
    | .bool false => return .restaurants
    | _ => throw "5111 Art. 25 Abs. 3: organisational separation of takeaway or delivery from restaurant service not established"
  | "foodFromVendingMachine" => return .food
  | "breakfastSuppliedWithAccommodation" => return .hotels
  | _ => return .restaurants

private def currentRatePeriod (raw : Lean.Json) : Except String Unit := do
  let single := raw.getObjValD TaxKernel.K.«suppliedOn».name
  let first := raw.getObjValD TaxKernel.K.«supplyPeriodStart».name
  let last := raw.getObjValD TaxKernel.K.«supplyPeriodEnd».name
  if single == .null && first == .null && last == .null then return ()
  let inconsistent := "Art. 26, 107 und 110: date or period of performance not established"
  let day := TaxKernel.K.«suppliedOn».str raw
  let start := TaxKernel.K.«supplyPeriodStart».str raw
  let finish := TaxKernel.K.«supplyPeriodEnd».str raw
  if single != .null && !validDate day then throw inconsistent
  if first != .null || last != .null then
    if !validDate start || !validDate finish || start > finish || (single != .null && (day < start || day > finish)) then throw inconsistent
    if start < "2024-01-01" && finish >= "2024-01-01" then
      throw "Art. 107 Abs. 3 und 110: separate consideration and rates on either side of the 2024 change not established"
  let supplied := if first != .null then start else day
  if supplied < "2024-01-01" then throw "Art. 107 Abs. 2 und 110: rate for performance before the 2024 change not determined"

private def ordinarySupplySite (record : Lean.Json) : Except String Bool := do
  let place := record.getObjValD TaxKernel.K.«placeOfSupply».name
  let country := record.getObjValD TaxKernel.K.«supplyCountry».name
  let missing := "5111 MWSTG Art. 3, 7, 8, 18 und 23: ordinary domestic supply in the common VAT area not established"
  if ![place, country].all (fun value => domesticPlace value true) || (place != .null && country != .null && place != country) ||
      ["export", "exported", "imported", "reverseCharge"].any (fun key => ![Lean.Json.null, .bool false].contains (record.getObjValD key)) then throw missing
  let valley := record.getObjValD TaxKernel.K.«supplyValley».name
  let municipality := record.getObjValD TaxKernel.K.«supplyMunicipality».name
  let special := [Lean.Json.str "Samnaun", .str "Sampuoir"].contains valley
  if !special then
    if [.str "Samnaun", .str "Valsot"].contains municipality || (valley != .null && (TaxKernel.K.«supplyValley».str record).isEmpty) then throw missing
    return true
  if ![place, country].all (fun value => [Lean.Json.null, .str "CH"].contains value) ||
      (municipality != .null && municipality != (if valley == .str "Samnaun" then .str "Samnaun" else .str "Valsot")) then throw missing
  for key in ["suppliedOn", "supplyPeriodStart", "supplyPeriodEnd"] do
    if record.getObjValD key != .null && (strField record key < "2025-01-01" || strField record key > "2026-12-31") then throw missing
  let label := TaxKernel.K.«good».str record
  let kind := TaxKernel.K.«sub».str record
  if (["hotels", "restaurants"].contains label && kind.isEmpty) ||
      ["mealServedAtCustomer", "mealPreparedAtCustomer", "suppliedForOnSiteConsumptionWithFacilities", "breakfastSuppliedWithAccommodation"].contains kind &&
        ["hotels", "restaurants", "food", "nonAlcoholic", "water"].contains label then return true
  if (["clothing", "books", "newspapers", "medicines"].contains label || monthlyHygiene record || plantDelivery record) &&
      ["combinedWithStandardService", "serviceOnly"].all (fun key => [Lean.Json.null, .bool false].contains (record.getObjValD key)) then return false
  throw "5111 CH-MWSTG Art. 4 und ZV Art. 1: goods, services or separate consideration in the named valley not established"

private def mealBasket (g : CanonGlobal) : List Charge × List String := Id.run do
  if g.consumption.isEmpty then return ([], [])
  let raw := TaxKernel.K.«consumption».arr g.raw
  let mut items := #[]
  let mut notes := #[]
  let mut priced := false
  let mut valleyGoods := false
  for (item, index) in g.consumption.zipIdx do
    let record := raw[index]?.getD .null
    let classified := do
      (currentRatePeriod record).mapError ("5111 " ++ ·)
      let good ← mealClass item.good record true
      return (good, ← ordinarySupplySite record)
    match classified with
    | .ok (good, true) => items := items.push { item with good }; priced := true
    | .ok (_, false) => items := items.push { item with amount := 0 }; priced := true; valleyGoods := true
    | .error reason =>
      items := items.push { item with amount := 0 }
      if item.amount > 0 && !notes.contains reason then notes := notes.push reason
  let lines := if priced then
    let line := basketVat { g with consumption := items.toList }
    [if valleyGoods then { line with statute := line.statute ++ "; Vereinbarung Art. 2; CH-MWSTG Art. 4 und ZV Art. 1 (Lieferung im Zollausschlussgebiet)" } else line]
    else []
  return (lines, notes.toList)

private def effectiveMethod (company : Lean.Json) : Bool :=
  [Lean.Json.null, .str "ordinary", .str "effective", .str "effektive Abrechnungsmethode", .str "Effektive Abrechnungsmethode"].contains (company.getObjValD TaxKernel.K.«vatRegime».name)

private inductive PriorLiability where
  | legacy
  | determined (liable : Bool) (limit : Nat)
  | unknown (reason : String)

private def priorLiability (g : CanonGlobal) : PriorLiability := Id.run do
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  let prior := raw.getObjValD TaxKernel.K.«liPriorWorldwideQualifyingTurnover».name
  let registered := raw.getObjValD TaxKernel.K.«vatRegistered».name
  if prior == .null || registered == .bool true then return .legacy
  let scope := "Art. 10–14: prior-period status outside the ordinary domestic enterprise assessment"
  let neutral := fun key => [Lean.Json.null, .bool false].contains (raw.getObjValD key)
  let domestic := fun (record : Lean.Json) => ["country", "residenceCountry", "establishmentCountry"].all fun key =>
    [Lean.Json.null, .str "LI"].contains (record.getObjValD key)
  if !domestic raw || !domestic g.raw || !neutral "nonResident" || g.raw.getObjValD TaxKernel.K.«nonResident».name == .bool true ||
      !neutral "vatGroup" || !neutral "vatGroupMember" || !neutral "publicBody" || !neutral "businessExpanded" ||
      raw.getObjValD TaxKernel.K.«businessExpandedOn».name != .null || !effectiveMethod raw ||
      ![Lean.Json.null, .bool false].contains registered then return .unknown scope
  let months := raw.getObjValD TaxKernel.K.«liPriorVatFinancialYearMonths».name
  if months != .null && months.getNat?.toOption != some 12 then return .unknown scope
  let started := raw.getObjValD TaxKernel.K.«businessStartedOn».name
  if started != .null then
    let some day := started.getStr?.toOption | return .unknown scope
    if !validDate day || day > s!"{g.year-1}-01-01" then return .unknown scope
  if !g.company.sales.any (fun sale => sale.net > 0 && !sale.exported && vat.classOf sale.good != .exempt) then
    return .unknown "Art. 10 Abs. 2: domestic taxable supplies and scope of enterprise exemption not established"
  let limit : Nat ← match raw.getObjValD TaxKernel.K.«liVatEnterpriseClass».name with
    | .null | .str "ordinaryBusiness" => pure 100000
    | .str "qualifyingCharitableOrganisation" | .str "qualifyingNonprofitVolunteerSportsOrCulturalAssociation" => pure 250000
    | _ => return .unknown scope
  let invalid := "Art. 10 Abs. 2 und 2a: qualifying net consideration for the completed prior financial year not determined"
  let some amount := prior.getNum?.toOption | return .unknown invalid
  if amount.mantissa < 0 || amount.exponent > 9 then return .unknown invalid
  if amount.mantissa.toNat ≥ limit * 10 ^ amount.exponent then return .determined true limit
  if registered == .bool false then return .determined false limit
  return .unknown "Art. 11 und Art. 14 Abs. 5: prior turnover below threshold; continuing registration or waiver not determined"

def withLiabilityNotes (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++
      (if g.entity != .company || g.company.sales.isEmpty then [] else match priorLiability g with
       | .unknown reason => ["5111 Mehrwertsteuer: " ++ reason]
       | _ => []) }

private def supplyVat (g : CanonGlobal) (prior : PriorLiability) : List Charge := Id.run do
  let company := g.company
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  let registeredAtSupply := TaxKernel.K.«vatRegistered».bool raw
  let (liable, ordinary) ← match prior with
    | .unknown _ => return []
    | .legacy => pure (registeredAtSupply || decide (company.turnover > vat.threshold), businessVat company registeredAtSupply)
    | .determined active limit =>
      let due := if active then vat.outputTax company.sales - divR .down (vat.inputTax company.inputs * vat.proRataBp company.sales) BP else 0
      let statute := vatStatute ++ s!"; Art. 10 Abs. 2 und 2a, Art. 14 Abs. 3: Vorjahresumsatz im In- und Ausland, Grenze CHF {limit}"
      pure (active, charge .vat vat.name (isum (company.sales.map (·.net))) id (fun _ => due)
        (eventTag := some .supplies) (bearer := .consumer) (statute := statute))
  let (products, others) := byProduct company.sales (TaxKernel.K.«sales».arr raw) true
  let (productInputs, otherInputs) := byProduct company.inputs (TaxKernel.K.«inputs».arr raw) true
  if (products.isEmpty && productInputs.isEmpty) || !liable then return [ordinary]
  let output := productVat.outputTax products + vat.outputTax others
  let inputs := productVat.inputTax productInputs + vat.inputTax otherInputs
  return [productCharge ordinary (TaxKernel.K.«sales».arr raw ++ TaxKernel.K.«inputs».arr raw) (output - divR .down (inputs * vat.proRataBp company.sales) BP)]

private def invoiceShare (raw : Lean.Json) (key : String) : Except String (Option Nat) := do
  let value := raw.getObjValD key
  if value == .null then return none
  let some share := value.getNat?.toOption | throw "Art. 30: use fraction not established"
  if share > 10000 then throw "Art. 30: use fraction exceeds 100 percent"
  return some share

private def invoiceTimed (company raw : Lean.Json) : Bool :=
  company.getObjValD TaxKernel.K.«liVatAccountingBasis».name != .null || company.getObjValD TaxKernel.K.«liVatTaxPeriod».name != .null ||
    ["invoiceReceivedOn", "invoicePaidOn", "invoiceInstalments", "invoicePaidInFull", "liVatAccountingBasis"].any fun key => raw.getObjValD key != .null

private def invoiceInYear (year : Nat) (company raw : Lean.Json) : Except String Bool := do
  let basis := company.getObjValD TaxKernel.K.«liVatAccountingBasis».name
  let received := raw.getObjValD TaxKernel.K.«invoiceReceivedOn».name
  let paid := raw.getObjValD TaxKernel.K.«invoicePaidOn».name
  let itemBasis := raw.getObjValD TaxKernel.K.«liVatAccountingBasis».name
  if ![Lean.Json.null, .bool true].contains (raw.getObjValD TaxKernel.K.«invoicePaidInFull».name) ||
      ![Lean.Json.null, .bool false].contains (raw.getObjValD TaxKernel.K.«invoiceInstalments».name) then
    throw "Art. 28 und 40: amounts and periods for a partially settled invoice not determined"
  if basis == .null && received == .null && paid == .null && itemBasis == .null && company.getObjValD TaxKernel.K.«liVatTaxPeriod».name == .null then return true
  let standard := basis == .null || basis == .str "agreed"
  if !(standard || basis == .str "authorisedCash") ||
      !(itemBasis == .null || itemBasis == (if standard then .str "agreed" else basis)) ||
      ![Lean.Json.null, .str "calendarYear"].contains (company.getObjValD TaxKernel.K.«liVatTaxPeriod».name) then
    throw "Art. 34 und 39: calendar period and applicable accounting basis not determined"
  if ["exported", "imported", "reverseCharge", "fictitiousInputVat"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key)) then
    throw "Art. 40: non-domestic or special input tax requires its own recognition event"
  for date in [received, paid] do
    if date != .null && !validDate (date.getStr?.toOption.getD "") then
      throw "Art. 40: invalid invoice receipt or payment date"
  if received != .null && paid != .null && (TaxKernel.K.«invoicePaidOn».str raw) < (TaxKernel.K.«invoiceReceivedOn».str raw) then
    throw "Art. 40: advance or staged payment not determined"
  let event := if standard then received else paid
  let some day := event.getStr?.toOption | throw (if standard then "Art. 40 Abs. 1: invoice receipt date not established" else "Art. 40 Abs. 2: payment date not established")
  return (day.take 4).toString.toNat? == some year

private def producerFacts (raw : Lean.Json) : Bool :=
  ["farmer", "forester", "horticulturalGrower", "livestockDealer", "milkCollectionCentre"].contains (TaxKernel.K.«supplierActivity».str raw) ||
    ["supplierGrownGrain", "supplierHarvestedTimber", "supplierGrownCutFlowers", "liveCattle", "rawMilk"].contains (TaxKernel.K.«sub».str raw)

private def producerInvoice (raw : Lean.Json) : Bool :=
  producerFacts raw && raw.getObjValD TaxKernel.K.«supplierVatLiable».name != .bool true

private def producerAmount (item : Supply) (raw : Lean.Json) (eligible : Option Nat) : Except String Int := do
  let missing := "Art. 28 Abs. 2: tax status, qualifying domestic supplier and goods, invoiced amount or eligible use not established"
  let kind := (TaxKernel.K.«supplierActivity».str raw, TaxKernel.K.«sub».str raw, TaxKernel.K.«good».str raw)
  if ![("farmer", "supplierGrownGrain", "food"), ("forester", "supplierHarvestedTimber", "other"),
       ("horticulturalGrower", "supplierGrownCutFlowers", "other"), ("livestockDealer", "liveCattle", "other"),
       ("milkCollectionCentre", "rawMilk", "food"), ("farmer", "rawMilk", "food"), ("farmer", "liveCattle", "other")].contains kind then throw missing
  if raw.getObjValD TaxKernel.K.«supplierVatLiable».name != .bool false || raw.getObjValD TaxKernel.K.«supplierCountry».name != .str "LI" || item.exported ||
      ["placeOfSupply", "supplyCountry"].any (fun key => ![Lean.Json.null, .str "LI"].contains (raw.getObjValD key)) ||
      ["imported", "export", "exported", "reverseCharge", "fictitiousInputVat", "vatCorrection"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key)) then throw missing
  for key in ["liDomesticInputVatPaid", "invoicedDomesticVat"] do
    let value := raw.getObjValD key
    if value != .null && (value.getNum?.toOption.map (·.mantissa)) != some 0 then throw missing
  let some amount := (raw.getObjValD TaxKernel.K.«invoicedAmount».name).getNat?.toOption | throw missing
  if (raw.getObjValD TaxKernel.K.«net».name).getNat?.toOption != some amount || Int.ofNat amount != item.net then throw missing
  let some share := eligible | throw missing
  return Int.ofNat amount * 26 * share

private def statedSite (record : Lean.Json) : Bool :=
  ["placeOfSupply", "supplyCountry", "supplyValley", "supplyMunicipality"].any fun key => record.getObjValD key != .null

private def invoiceFraction (year : Nat) (company : Lean.Json) (item : Supply) (raw : Lean.Json) : Except String (Option Int) := do
  let business ← invoiceShare raw "businessUseBp"
  let eligible ← invoiceShare raw "liVatDeductibleUseBp"
  let paid := raw.getObjValD TaxKernel.K.«liDomesticInputVatPaid».name
  if let some usage := eligible then
    if usage > business.getD 10000 then throw "Art. 30: deductible use exceeds business use"
  if business == some 0 || eligible == some 0 then return some 0
  if !(← invoiceInYear year company raw) then return some 0
  if item.net != 0 && !(currentRatePeriod raw).isOk then
    if !producerInvoice raw && (paid.getNum?.toOption.map (·.mantissa)) == some 0 then return some 0
    currentRatePeriod raw
  if producerInvoice raw then return some (← producerAmount item raw eligible)
  if statedSite raw then
    let openClaim := "Art. 28: tax actually invoiced in the common area, import tax or correction not established"
    if ["imported", "reverseCharge", "export", "exported", "fictitiousInputVat"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key)) then throw openClaim
    let stated := raw.getObjValD TaxKernel.K.«invoicedDomesticVat».name
    if item.net < 0 then throw openClaim
    if stated != .null then
      let some amount := stated.getNum?.toOption | throw openClaim
      if amount.mantissa < 0 || amount.exponent > 2 then throw openClaim
      if paid == .null then
        if amount.mantissa == 0 then return some 0 else throw openClaim
      let some actual := paid.getNum?.toOption | throw openClaim
      if actual.mantissa < 0 || actual.exponent > 2 || actual.mantissa * 10 ^ amount.exponent > amount.mantissa * 10 ^ actual.exponent then throw openClaim
    if let .ok amount := paid.getNum? then
      if amount.mantissa == 0 && amount.exponent <= 2 then return some 0
    if item.net == 0 && paid == .null && stated == .null then return some 0
    if ![Lean.Json.null, .arr #[]].contains (raw.getObjValD TaxKernel.K.«considerationCorrections».name) &&
        ["placeOfSupply", "supplyCountry"].any (fun key => !domesticPlace (raw.getObjValD key) false) then throw openClaim
    let ordinary ← ordinarySupplySite raw
    if !ordinary then
      if paid == .null && raw.getObjValD TaxKernel.K.«invoicedDomesticVat».name == .null then return some 0
      throw openClaim
    if ![Lean.Json.null, .bool true].contains (raw.getObjValD TaxKernel.K.«supplierVatLiable».name) then throw openClaim
  if paid == .null && eligible.isNone && (business.isNone || business == some 10000) then return none
  let missing := "Art. 28–30: evidenced domestic VAT paid and final deductible use not both established"
  if ["imported", "reverseCharge", "fictitiousInputVat"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key)) || item.exported || item.net < 0 then throw missing
  let some amount := paid.getNum?.toOption | throw missing
  if amount.mantissa < 0 || amount.exponent > 2 then throw missing
  let cents := amount.mantissa * 10 ^ (2 - amount.exponent)
  let rate := (if monthlyHygiene raw || retailPlantAt (statedSite raw) raw then productVat else vat).rateOf item.good
  if cents > (item.net * rate + 99) / 100 then throw "Art. 25 und 28: paid VAT inconsistent with ordinary domestic invoice"
  if cents == 0 then return some 0
  let some share := eligible | throw missing
  return some (10 * cents * share)

private def invoiceAssessment (g : CanonGlobal) (prior : PriorLiability) (timedActive : Bool) : Except String (List Charge) := do
  let company := g.company
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  let original := if company.sales.isEmpty then [] else supplyVat g prior
  if company.inputs.isEmpty then return original
  let noSales := company.sales.all (fun sale => sale.net == 0)
  let inputs := TaxKernel.K.«inputs».arr raw
  let timed := inputs.any (invoiceTimed raw)
  let specified := timed || inputs.any statedSite || inputs.any (fun invoice => !(currentRatePeriod invoice).isOk) || inputs.any producerInvoice || inputs.any fun invoice => ["businessUseBp", "liVatDeductibleUseBp", "liDomesticInputVatPaid"].any fun key => invoice.getObjValD key != .null
  if !specified && company.inputs.all (fun item => item.net == 0) then return original
  if !specified && !noSales then return original
  let registered := TaxKernel.K.«vatRegistered».bool raw
  if noSales && !registered && !timedActive then
    if !specified && company.sales.isEmpty then return []
    if !company.sales.isEmpty && !registered && company.turnover ≤ vat.threshold && !specified then return original
    throw "Art. 28 und 36: registration and deductible use for input-only period not established"
  if !noSales then
    match prior with
    | .unknown _ | .determined false _ => return original
    | .legacy => if !registered && company.turnover ≤ vat.threshold then return original
    | _ => pure ()
  if inputs.any producerInvoice then
    for record in [g.raw, raw] do
      if ["country", "residenceCountry", "establishmentCountry"].any (fun key => ![Lean.Json.null, .str "LI"].contains (record.getObjValD key)) ||
          ["nonResident", "vatGroup", "vatGroupMember", "vatRegistrationChanged", "vatMethodChanged"].any (fun key => ![Lean.Json.null, .bool false].contains (record.getObjValD key)) then
        throw "Art. 28 Abs. 2: continuing ordinary domestic assessment not established"
  let subsidy := raw.getObjValD TaxKernel.K.«vatSubsidyReduction».name
  if !effectiveMethod raw || !(subsidy == .null || subsidy == .bool false || subsidy.getNat?.toOption == some 0) then
    throw "Art. 33 und 36: special method or subsidy reduction not determined"
  let mut measured : Int := 0
  let mut ordinary : Int := 0
  let mut found := false
  for (item, index) in company.inputs.zipIdx do
    let invoice := inputs[index]?.getD .null
    if let some fraction ← invoiceFraction g.year raw item invoice then
      measured := measured + fraction
      found := true
    else
      if noSales && (item.net != 0 || invoice.getObjValD TaxKernel.K.«invoicedDomesticVat».name != .null) then throw "Art. 28–30 und 36: input-only period lacks evidenced VAT and deductible use"
      ordinary := ordinary + (if monthlyHygiene invoice || retailPlantAt (statedSite invoice) invoice then productVat else vat).inputTax [item]
  if !found then return original
  let (products, others) := byProduct company.sales (TaxKernel.K.«sales».arr raw) true
  let output := productVat.outputTax products + vat.outputTax others
  let credit := (measured + 1000 * ordinary * vat.proRataBp company.sales) / 10000000
  let statute := (original.head?.map (·.statute)).getD vatStatute ++ "; Art. 28–30, 36 und 78: Vorsteuer nach Verwendung, Saldo vor Verrechnung" ++ (if inputs.any producerInvoice then "; MWSTG Art. 28 Abs. 2: 2,6 % des in Rechnung gestellten Betrags" else "") ++ (if timed then "; Art. 39–40: Zeitpunkt des Vorsteuerabzugs" else "")
  let statute := if inputs.any (fun invoice => retailPlantAt (statedSite invoice) invoice) && !statute.contains plantStatute then statute ++ plantStatute else statute
  return [charge .vat vat.name (isum (company.sales.map (·.net))) id (fun _ => output) (credit := credit) (refundable := true)
    (eventTag := some .supplies) (bearer := .consumer) (statute := statute)]

private def saleTimed (raw : Lean.Json) : Bool :=
  !(currentRatePeriod raw).isOk || ["invoiceIssuedOn", "considerationReceivedOn", "invoiceIssued", "suppliedOn", "liVatAccountingBasis"].any (fun key => raw.getObjValD key != .null) ||
    ["advancePayment", "invoiceInstalments", "considerationPartial", "vatCorrection"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key))

private def saleRecognitionYear (company raw : Lean.Json) (item : Supply) : Except String Nat := do
  let basis := company.getObjValD TaxKernel.K.«liVatAccountingBasis».name
  let agreed := basis == .null || basis == .str "agreed"
  let method := raw.getObjValD TaxKernel.K.«liVatAccountingBasis».name
  if !(agreed || basis == .str "authorisedCash") || !(method == .null || method == (if agreed then .str "agreed" else basis)) then
    throw "Art. 39: applicable accounting basis not established"
  if item.net < 0 || item.exported || ["placeOfSupply", "supplyCountry"].any (fun key => !domesticPlace (raw.getObjValD key) true) || ["invoiceInstalments", "considerationPartial", "reverseCharge", "imported", "vatCorrection", "export", "exported"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key)) then
    throw "Art. 40–41: transaction requires a separate assessment of scope, part-payments or corrections"
  let issued := raw.getObjValD TaxKernel.K.«invoiceIssuedOn».name
  let received := raw.getObjValD TaxKernel.K.«considerationReceivedOn».name
  let supplied := raw.getObjValD TaxKernel.K.«suppliedOn».name
  let hasInvoice := raw.getObjValD TaxKernel.K.«invoiceIssued».name
  let advance := raw.getObjValD TaxKernel.K.«advancePayment».name
  if ![Lean.Json.null, .bool true, .bool false].contains hasInvoice || ![Lean.Json.null, .bool true, .bool false].contains advance || (hasInvoice == .bool false && issued != .null) then
    throw "Art. 40: inconsistent invoice or payment facts"
  for date in [issued, received, supplied] do
    if date != .null && !validDate (date.getStr?.toOption.getD "") then throw "Art. 40: invalid seller event date"
  let earlier := fun (first second : Lean.Json) => first != .null && second != .null && decide (first.getStr?.toOption.getD "" < second.getStr?.toOption.getD "")
  let start := raw.getObjValD TaxKernel.K.«supplyPeriodStart».name
  let finish := raw.getObjValD TaxKernel.K.«supplyPeriodEnd».name
  let bounded := validDate (TaxKernel.K.«supplyPeriodStart».str raw) && validDate (TaxKernel.K.«supplyPeriodEnd».str raw) && !earlier finish start &&
    (supplied == .null || (!earlier supplied start && !earlier finish supplied))
  let first := if bounded then start else supplied
  let last := if bounded then finish else supplied
  if (advance == .bool false && earlier received first) || (advance == .bool true && last != .null && received != .null && !earlier received last) then
    throw "Art. 40: advance conflicts with performance and collection dates"
  let paidDuring := bounded && received != .null && !earlier received first && earlier received last
  if paidDuring && advance == .null && agreed && hasInvoice != .bool false && !earlier received issued &&
      (issued == .null || (TaxKernel.K.«invoiceIssuedOn».str raw).take 4 != (TaxKernel.K.«considerationReceivedOn».str raw).take 4) then
    throw "Art. 26 und 40: annual allocation of the undivided payment during performance not established"
  let prepaid := advance == .bool true || earlier received first
  if prepaid && vat.classOf item.good == .exempt then throw "Art. 40 Abs. 1 Bst. c: tax treatment of advance on exempt supply not determined"
  let cashEvent := !agreed || prepaid || hasInvoice == .bool false || earlier received issued
  let event := if cashEvent then received else issued
  let some day := event.getStr?.toOption | throw (if cashEvent then "Art. 40: receipt of consideration not established" else "Art. 40: invoice issue date not established")
  let some annual := (day.take 4).toString.toNat? | throw "Art. 40: year of recognition not established"
  return annual

private def saleInYear (year : Nat) (company raw : Lean.Json) (item : Supply) : Except String Bool := do
  if !saleTimed raw then return true
  let current := (← saleRecognitionYear company raw item) == year
  if current && item.net != 0 then currentRatePeriod raw
  return current

private def companyAssessment (g : CanonGlobal) : Except String (List Charge) := do
  let prior := priorLiability g
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  let sales := TaxKernel.K.«sales».arr raw
  let assess := fun entity active => (invoiceAssessment entity prior active).mapError (fun msg => "5111 Vorsteuer: " ++ msg)
  if !sales.any saleTimed then return ← assess g false
  let liable := match prior with
    | .determined active _ => active
    | .unknown _ => false
    | .legacy => TaxKernel.K.«vatRegistered».bool raw || decide (g.company.turnover > vat.threshold)
  if !liable then return ← assess g false
  let domestic := fun (record : Lean.Json) => ["country", "residenceCountry", "establishmentCountry"].all fun key => [Lean.Json.null, .str "LI"].contains (record.getObjValD key)
  if !domestic raw || !domestic g.raw || g.raw.getObjValD TaxKernel.K.«nonResident».name == .bool true || ![Lean.Json.null, .str "calendarYear"].contains (raw.getObjValD TaxKernel.K.«liVatTaxPeriod».name) || !effectiveMethod raw || ["nonResident", "vatGroup", "vatGroupMember"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key)) then
    throw "5111 Umsatzsteuer: Art. 34, 36 und 40: ordinary domestic calendar year not established"
  let mut projected : Array Supply := #[]
  let mut shifted := false
  for (item, index) in g.company.sales.zipIdx do
    let rawSale := sales[index]?.getD .null
    let current ← (saleInYear g.year raw rawSale item).mapError (fun msg => "5111 Umsatzsteuer: " ++ msg)
    projected := projected.push (if current then item else { item with net := 0 })
    if !current && item.net != 0 then shifted := true
  if shifted then
    let rawInputs := TaxKernel.K.«inputs».arr raw
    for (item, index) in g.company.inputs.zipIdx do
      if item.net != 0 then
        let value ← (invoiceFraction g.year raw item (rawInputs[index]?.getD .null)).mapError (fun msg => "5111 Vorsteuer: " ++ msg)
        if value.isNone then throw "5111 Vorsteuer: Art. 30: allocation of inputs not established across sales periods"
  let annual := { g with company := { g.company with sales := projected.toList } }
  let charges ← assess annual true
  return charges.map fun line => { line with statute := line.statute ++ "; Art. 39–40: Entstehung der Umsatzsteuerschuld" }

private def hasChange (invoice : Lean.Json) : Bool :=
  let value := invoice.getObjValD TaxKernel.K.«considerationCorrections».name
  value != .null && value != .arr #[]

private def changeAmount (raw : Lean.Json) (key : String) : Except String Int := do
  let some amount := (raw.getObjValD key).getNat?.toOption | throw ("Art. 41: documented nonnegative whole-franc amount required: " ++ key)
  return Int.ofNat amount

private def changeDay (raw : Lean.Json) (key : String) : Except String String := do
  let day := strField raw key
  if !validDate day then throw ("Art. 39–41: valid event date required: " ++ key)
  return day

private def plantPriceChange (raw doc : Lean.Json) (corrected : Int) : Except String Unit := do
  let missing := "Art. 19, 25 und 41: unchanged domestic plant delivery and revised plant consideration not established"
  if !retailPlant raw then throw missing
  let neutral := fun (record : Lean.Json) (key : String) => [Lean.Json.null, .bool false].contains (record.getObjValD key)
  for key in ["good", "sub", "supplierActivity", "liVatDeductibleUseBp"] do
    if doc.getObjValD key != .null && doc.getObjValD key != raw.getObjValD key then throw missing
  for key in ["supplierCountry", "placeOfSupply", "supplyCountry"] do
    if ![Lean.Json.null, .str "LI"].contains (doc.getObjValD key) then throw missing
  if ![Lean.Json.null, .bool true].contains (doc.getObjValD TaxKernel.K.«supplierVatLiable».name) ||
      ["ownProduction", "export", "exported", "serviceOnly", "artificial", "imported", "reverseCharge", "fictitiousInputVat", "vatCorrection", "vatNotificationProcedure"].any (fun key => !neutral doc key) then throw missing
  if ["vatNotificationProcedure", "selfBilledCreditNote"].any (fun key => !neutral raw key) || raw.getObjValD TaxKernel.K.«revokingInvoiceDocument».name != .null then throw missing
  if doc.getObjValD TaxKernel.K.«correctedInvoicedAmount».name != .null then
    if (← changeAmount doc "correctedInvoicedAmount") != corrected + (← changeAmount doc "correctedDomesticVat") then throw missing
  if doc.getObjValD TaxKernel.K.«businessUseBp».name != .null then
    if (← invoiceShare doc "businessUseBp") != some ((← invoiceShare raw "businessUseBp").getD 10000) then throw missing
  let combined := raw.getObjValD TaxKernel.K.«combinedWithStandardService».name == .bool true
  if ![Lean.Json.null, .bool combined].contains (doc.getObjValD TaxKernel.K.«combinedWithStandardService».name) then throw missing
  let separate := doc.getObjValD TaxKernel.K.«separatelyInvoiced».name
  if ![Lean.Json.null, .bool true, .bool false].contains separate || (combined && separate == .bool false) then throw missing
  if doc.getObjValD TaxKernel.K.«separatelyInvoicedPlantAmount».name != .null then
    if separate == .bool false || (← changeAmount doc "separatelyInvoicedPlantAmount") != corrected then throw missing

private def invoiceChange (year : Nat) (company raw doc : Lean.Json) (sale : Bool) (item : Supply) : Except String (Int × Int) := do
  let neutral := fun (record : Lean.Json) (key : String) => [Lean.Json.null, .bool false].contains (record.getObjValD key)
  let method := company.getObjValD TaxKernel.K.«liVatAccountingBasis».name
  let agreed := method == .null || method == .str "agreed"
  let actualMethod := raw.getObjValD TaxKernel.K.«liVatAccountingBasis».name
  if !(agreed || method == .str "authorisedCash") || !(actualMethod == .null || actualMethod == (if agreed then .str "agreed" else method)) then
    throw "Art. 39: accounting basis of original and change not established"
  if doc.getObjValD TaxKernel.K.«correctedInvoiceDelivered».name != .bool true || ![Lean.Json.null, .str "considerationChange"].contains (doc.getObjValD TaxKernel.K.«kind».name) ||
      ["reversal", "originalInvoiceError", "changeOfUse", "partialSettlement"].any (fun key => !neutral doc key) ||
      ["advancePayment", "invoiceInstalments", "considerationPartial", "reverseCharge", "fictitiousInputVat", "imported", "vatCorrection", "export", "exported"].any (fun key => !neutral raw key) ||
      ![Lean.Json.null, .bool true].contains (raw.getObjValD TaxKernel.K.«invoiceIssued».name) || ![Lean.Json.null, .bool true].contains (raw.getObjValD TaxKernel.K.«invoicePaidInFull».name) ||
      ["supplyCountry", "placeOfSupply"].any (fun key => ![Lean.Json.null, .str "LI"].contains (raw.getObjValD key)) || item.exported then
    throw "Art. 27–31 und 41: ordinary domestic price change, unchanged use and delivered document not established"
  let issued ← changeDay raw (if sale then "invoiceIssuedOn" else "invoiceReceivedOn")
  let settled ← changeDay raw (if sale then "considerationReceivedOn" else "invoicePaidOn")
  let booked ← changeDay doc "bookedOn"
  let paid ← changeDay doc "settledOn"
  let originalYear ← if sale then saleRecognitionYear company raw item else pure (((if agreed then issued else settled).take 4).toString.toNat?.getD 0)
  if ![2025, 2026].contains originalYear || (!sale && settled < issued) || booked < issued || paid < issued || booked < settled || paid < settled then
    throw "Art. 40–41: distinct subsequent price change of a supported original transaction not established"
  let recognition := if agreed then booked else paid
  if (recognition.take 4).toString.toNat? == some year then
    currentRatePeriod raw
  if !sale && producerInvoice raw then
    let unknown := "Art. 28 Abs. 2 und 41 Abs. 2: unchanged producer supply, original claim and revised invoice amount not established"
    for key in ["supplierActivity", "supplierCountry", "supplierVatLiable", "good", "sub", "businessUseBp", "liVatDeductibleUseBp", "supplyCountry", "placeOfSupply"] do
      if doc.getObjValD key != .null && doc.getObjValD key != raw.getObjValD key then throw unknown
    if ["imported", "reverseCharge", "export", "exported", "fictitiousInputVat", "vatCorrection"].any (fun key => !neutral doc key) then throw unknown
    let eligible ← invoiceShare raw "liVatDeductibleUseBp"
    let business ← invoiceShare raw "businessUseBp"
    if eligible.getD 0 > business.getD 10000 then throw unknown
    let share := if business == some 0 then some 0 else eligible
    let initial ← producerAmount item raw share
    let some part := share | throw unknown
    if item.net ≤ 0 || (← changeAmount doc "originalNet") != item.net || (← changeAmount doc "correctedDomesticVat") != 0 then throw unknown
    if doc.getObjValD TaxKernel.K.«originalDomesticVat».name != .null then
      if (← changeAmount doc "originalDomesticVat") != 0 then throw unknown
    let corrected ← changeAmount doc "correctedNet"
    if doc.getObjValD TaxKernel.K.«correctedInvoicedAmount».name != .null then
      if (← changeAmount doc "correctedInvoicedAmount") != corrected then throw unknown
    let finalCredit := corrected * 26 * part
    if initial % 10000000 != 0 || finalCredit % 10000000 != 0 ||
        (← changeAmount doc "originalInputCreditClaimed") != initial / 10000000 then throw unknown
    if (recognition.take 4).toString.toNat? != some year then return (0, 0)
    return (0, (finalCredit - initial) / 10000000)
  let current := (recognition.take 4).toString.toNat? == some year
  if !current && !plantDelivery raw then return (0, 0)
  let original ← changeAmount doc "originalNet"
  let corrected ← changeAmount doc "correctedNet"
  let stated ← changeAmount doc "correctedDomesticVat"
  if plantDelivery raw then
    plantPriceChange raw doc corrected
    if ![Lean.Json.null, if agreed then .str "agreed" else .str "authorisedCash"].contains (doc.getObjValD TaxKernel.K.«liVatAccountingBasis».name) then throw "Art. 39 und 41: accounting basis of revised plant invoice not established"
  let rate := (if reducedProduct raw then productVat else vat).rateOf item.good
  if original != item.net || original != (← changeAmount raw "net") || original ≤ 0 || rate ≤ 0 || (original * rate) % BP != 0 || corrected * rate != stated * BP then
    throw "Art. 24–25 und 41: original base, rate or evidenced whole-franc invoice tax does not reconcile"
  let initial := original * rate / BP
  let delta := stated - initial
  if doc.getObjValD TaxKernel.K.«originalDomesticVat».name != .null then
    if (← changeAmount doc "originalDomesticVat") != initial then throw "Art. 27 und 41: originally assessed invoice tax does not reconcile"
  if plantDelivery raw then
    if raw.getObjValD TaxKernel.K.«invoicedAmount».name != .null then
      if (← changeAmount raw "invoicedAmount") != original + initial then throw "Art. 24 und 41: original gross plant invoice does not reconcile"
    if raw.getObjValD TaxKernel.K.«invoicedDomesticVat».name != .null then
      if (← changeAmount raw "invoicedDomesticVat") != initial then throw "Art. 25, 27 und 41: original stated tax differs from the ordinary plant invoice"
      if sale && (![Lean.Json.null, .bool true].contains (raw.getObjValD TaxKernel.K.«registeredAtIssue».name) || company.getObjValD TaxKernel.K.«vatRegistered».name != .bool true) then throw "Art. 27 und 41: registration on the original plant invoice not established"
  if sale then return (if current then (corrected - original, delta) else (0, 0))
  let eligible ← invoiceShare raw "liVatDeductibleUseBp"
  let business ← invoiceShare raw "businessUseBp"
  if eligible.getD 0 > business.getD 10000 then throw "Art. 30: original deductible use exceeds business use"
  let share ← match business, eligible with
    | some 0, _ => pure 0
    | _, some part => pure part
    | _, _ => throw "Art. 28–30 und 41: original final qualifying use not established"
  if share != 0 then
    if (← changeAmount raw "liDomesticInputVatPaid") != initial then throw "Art. 28 und 41: paid original input tax does not reconcile"
  if (initial * share) % BP != 0 || (stated * share) % BP != 0 then throw "Art. 41: partial-franc input adjustment not determined"
  if doc.getObjValD TaxKernel.K.«originalInputCreditClaimed».name != .null then
    if (← changeAmount doc "originalInputCreditClaimed") != initial * share / BP then throw "Art. 28 und 41: actual original input credit differs from the reconstructed invoice history"
  return (0, if current then delta * share / BP else 0)

private def adjustedVat (g : CanonGlobal) : Except String (List Charge) := do
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let sales := TaxKernel.K.«sales».arr company
  let inputs := TaxKernel.K.«inputs».arr company
  if !(sales.any hasChange || inputs.any hasChange) then return ← companyAssessment g
  let problem := "5111 Entgeltkorrektur: "
  let neutral := fun key => [Lean.Json.null, .bool false].contains (company.getObjValD key)
  let domestic := fun (record : Lean.Json) => ["country", "residenceCountry", "establishmentCountry"].all fun key => [Lean.Json.null, .str "LI"].contains (record.getObjValD key)
  let active := match priorLiability g with
    | .determined liable _ => liable
    | .unknown _ => false
    | .legacy => TaxKernel.K.«vatRegistered».bool company || decide (g.company.turnover > vat.threshold)
  if !active || !domestic company || !domestic g.raw || g.raw.getObjValD TaxKernel.K.«nonResident».name == .bool true || ![Lean.Json.null, .str "calendarYear"].contains (company.getObjValD TaxKernel.K.«liVatTaxPeriod».name) ||
      !effectiveMethod company || ![Lean.Json.null, .bool false, .num 0].contains (company.getObjValD TaxKernel.K.«vatSubsidyReduction».name) ||
      ["nonResident", "vatGroup", "vatGroupMember", "vatRegistrationChanged", "vatMethodChanged"].any (fun key => !neutral key) then
    throw (problem ++ "Art. 28, 34, 36 und 41: continuing ordinary domestic assessment not established")
  let mut base : Int := 0
  let mut output : Int := 0
  let mut credit : Int := 0
  let mut seen : List (Bool × String) := []
  for (sale, entries, items) in [(true, sales, g.company.sales), (false, inputs, g.company.inputs)] do
    for (invoice, index) in entries.zipIdx do
      if !hasChange invoice then continue
      let invoiceId := TaxKernel.K.«invoiceId».str invoice
      let some docs := (invoice.getObjValD TaxKernel.K.«considerationCorrections».name).getArr?.toOption | throw (problem ++ "Art. 41: document list required")
      if invoiceId.isEmpty || (entries.filter (fun entry => TaxKernel.K.«invoiceId».str entry == invoiceId)).size != 1 || docs.size != 1 then
        throw (problem ++ "Art. 41: unique original invoice and single subsequent document not established")
      let doc := docs[0]?.getD .null
      let docId := TaxKernel.K.«documentId».str doc
      if TaxKernel.K.«originalInvoiceId».str doc != invoiceId || (doc.getObjValD TaxKernel.K.«documentId».name != .null && (docId.isEmpty || seen.contains (sale, docId))) then
        throw (problem ++ "Art. 41: conflicting or duplicate document reference")
      if !docId.isEmpty then seen := (sale, docId) :: seen
      let some item := items[index]? | throw (problem ++ "Art. 41: original supply not found")
      let (netChange, taxChange) ← (invoiceChange g.year company invoice doc sale item).mapError (problem ++ ·)
      base := base + netChange
      if sale then output := output + taxChange else credit := credit + taxChange
  let lines ← companyAssessment g
  if base == 0 && output == 0 && credit == 0 then return lines
  if base != 0 then
    for (purchase, index) in g.company.inputs.zipIdx do
      if purchase.net != 0 then
        let amount ← (invoiceFraction g.year company purchase (inputs[index]?.getD .null)).mapError (problem ++ ·)
        if amount.isNone then throw (problem ++ "Art. 30 und 41: impact on unallocated purchase credit not determined")
  let [line] := lines | throw (problem ++ "Art. 41: original annual assessment not established")
  return [{ line with base := line.base + base, relieved := line.relieved + base, gross := line.gross + output, credit := line.credit + credit, due := line.due + output - credit, statute := line.statute ++ "; MWSTG Art. 41 Abs. 1–2: nachträgliche Entgeltänderung" }]

private def statedFrancs (value : Lean.Json) : Except String Int := do
  let some amount := value.getNat?.toOption | throw "Art. 27: nonnegative documented whole-franc amount required"
  return Int.ofNat amount

private def statedRelief (invoice : Lean.Json) (ordinary stated : Int) (year : Nat) : Except String Bool := do
  let result := invoice.getObjValD TaxKernel.K.«noRevenueLossEstablished».name
  if ![Lean.Json.null, .bool false, .bool true].contains result then throw "Art. 27 Abs. 2: no-loss finding not established"
  if result == .bool true then return true
  let claimed := invoice.getObjValD TaxKernel.K.«recipientFinalInputVatClaimed».name
  let returned := invoice.getObjValD TaxKernel.K.«recipientInputVatRepaidToState».name
  let mut partialReturn := false
  if claimed != .null then
    let amount ← statedFrancs claimed
    let repaid ← if returned == .null then pure 0 else statedFrancs returned
    if amount > stated || repaid > amount then throw "Art. 27 Abs. 2 Bst. b: recipient claim and repayment inconsistent"
    if amount == repaid then return true
    partialReturn := repaid > 0
  else if returned != .null then throw "Art. 27 Abs. 2 Bst. b: original recipient claim not established"
  let correction := invoice.getObjValD TaxKernel.K.«revokingInvoiceDocument».name
  if correction != .null then
    let date := TaxKernel.K.«receivedOn».str correction
    let issued := TaxKernel.K.«invoiceIssuedOn».str invoice
    if (TaxKernel.K.«invoiceId».str invoice).isEmpty || TaxKernel.K.«originalInvoiceId».str correction != TaxKernel.K.«invoiceId».str invoice ||
        correction.getObjValD TaxKernel.K.«revokesOriginal».name != .bool true || correction.getObjValD TaxKernel.K.«commerciallyPermitted».name != .bool true ||
        !validDate issued || !validDate date || date < issued || (date.take 4).toString.toNat? != some year then
      throw "Art. 27 Abs. 4: effect of revocation, delivery or reporting period not determined"
    if (← statedFrancs (correction.getObjValD TaxKernel.K.«replacementDomesticVat».name)) != ordinary then throw "Art. 27 Abs. 4: replacement invoice tax does not reconcile"
    return true
  if partialReturn then throw "Art. 27 Abs. 2 Bst. b: remaining revenue loss on partial repayment not established"
  return false

private def statedExcess (g : CanonGlobal) (company invoice : Lean.Json) (item : Supply) : Except String Int := do
  let stated ← statedFrancs (invoice.getObjValD TaxKernel.K.«invoicedDomesticVat».name)
  if stated == 0 || (retailPlant invoice && hasChange invoice) then return 0
  let domestic := fun (raw : Lean.Json) => ["country", "residenceCountry", "establishmentCountry"].all fun key => [Lean.Json.null, .str "LI"].contains (raw.getObjValD key)
  let neutral := fun (raw : Lean.Json) (key : String) => [Lean.Json.null, .bool false].contains (raw.getObjValD key)
  if !domestic company || !domestic g.raw || g.raw.getObjValD TaxKernel.K.«nonResident».name == .bool true || !effectiveMethod company ||
      ![Lean.Json.null, .str "calendarYear"].contains (company.getObjValD TaxKernel.K.«liVatTaxPeriod».name) || ![Lean.Json.null, .str "agreed", .str "authorisedCash"].contains (company.getObjValD TaxKernel.K.«liVatAccountingBasis».name) || ["nonResident", "vatGroup", "vatGroupMember", "vatNotificationProcedure", "vatRegistrationChanged"].any (fun key => !neutral company key) ||
      item.exported || item.net < 0 || ["placeOfSupply", "supplyCountry"].any (fun key => ![Lean.Json.null, .str "LI"].contains (invoice.getObjValD key)) ||
      ["selfBilledCreditNote", "invoiceInstalments", "considerationPartial", "advancePayment", "reverseCharge", "imported", "export", "exported", "vatNotificationProcedure"].any (fun key => !neutral invoice key) ||
      ![Lean.Json.null, .bool true].contains (invoice.getObjValD TaxKernel.K.«invoiceIssued».name) || hasChange invoice then
    throw "Art. 27: ordinary domestic seller invoice and unchanged registration required"
  let issued := invoice.getObjValD TaxKernel.K.«invoiceIssuedOn».name
  let paid := invoice.getObjValD TaxKernel.K.«considerationReceivedOn».name
  if issued != .null || paid != .null then
    let issue := TaxKernel.K.«invoiceIssuedOn».str invoice
    let receipt := TaxKernel.K.«considerationReceivedOn».str invoice
    if !validDate issue || !validDate receipt || issue.take 4 != receipt.take 4 then throw "Art. 27 und 40: original statement and collection period not established"
    if (issue.take 4).toString.toNat? != some g.year then return 0
  currentRatePeriod invoice
  let registered := company.getObjValD TaxKernel.K.«vatRegistered».name
  if invoice.getObjValD TaxKernel.K.«registeredAtIssue».name != .null && invoice.getObjValD TaxKernel.K.«registeredAtIssue».name != registered then throw "Art. 27: original registration at time of issue not established"
  let rate := (if reducedProduct invoice then productVat else vat).rateOf item.good
  if registered != .bool true && company.getObjValD TaxKernel.K.«liPriorWorldwideQualifyingTurnover».name == .null && [Lean.Json.null, .bool false].contains registered && g.company.sales.length == 1 && g.company.inputs.isEmpty then
    if item.net != (← statedFrancs (invoice.getObjValD TaxKernel.K.«net».name)) || (item.net * rate) % BP != 0 then throw "Art. 25 und 27: ordinary invoice value not established"
    let tariff := item.net * rate / BP
    if stated ≥ tariff && invoice.getObjValD TaxKernel.K.«revokingInvoiceDocument».name == .null then
      let relief ← statedRelief invoice tariff stated g.year
      if !relief then return stated - (if g.company.turnover > vat.threshold then tariff else 0)
  let ordinary ← if registered == .bool true then do
      if item.net != (← statedFrancs (invoice.getObjValD TaxKernel.K.«net».name)) || (item.net * rate) % BP != 0 then throw "Art. 25 und 27: ordinary invoice tax requires separate valuation"
      pure (item.net * rate / BP)
    else match priorLiability g with
    | .determined false _ => pure 0
    | _ => throw "Art. 10 und 27: original ordinary liability and registration not established"
  if stated ≤ ordinary then return 0
  if ← statedRelief invoice ordinary stated g.year then return 0
  return stated - ordinary

private def withStatedVat (g : CanonGlobal) : Except String (List Charge) := do
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let sales := TaxKernel.K.«sales».arr company
  let lines ← adjustedVat g
  if !sales.any (fun invoice => invoice.getObjValD TaxKernel.K.«invoicedDomesticVat».name != .null) then return lines
  let mut excess : Int := 0
  for (invoice, index) in sales.zipIdx do
    if invoice.getObjValD TaxKernel.K.«invoicedDomesticVat».name == .null then continue
    let id := TaxKernel.K.«invoiceId».str invoice
    if !id.isEmpty && (sales.filter (fun other => TaxKernel.K.«invoiceId».str other == id)).size != 1 then throw "5111 Steuerausweis: Art. 27: unique original invoice not established"
    let some item := g.company.sales[index]? | throw "5111 Steuerausweis: Art. 27: corresponding supply not established"
    let addition ← (statedExcess g company invoice item).mapError ("5111 Steuerausweis: " ++ ·)
    excess := excess + addition
  if excess == 0 then return lines
  let [line] := lines | throw "5111 Steuerausweis: Art. 27: underlying annual assessment unresolved"
  return [{ line with gross := line.gross + excess, due := line.due + excess, statute := line.statute ++ "; MWSTG Art. 27 Abs. 1–4: ausgewiesene Inlandsteuer" }]

private def linkedPerformance (g : CanonGlobal) : Except String CanonGlobal := do
  let mut company := g.raw.getObjValD TaxKernel.K.«company».name
  let fields := ["suppliedOn", "supplyPeriodStart", "supplyPeriodEnd"]
  for streamKey in ["sales", "inputs"] do
    let original := arrField company streamKey
    let mut entries := original
    for (invoice, index) in original.zipIdx do
      let docs := TaxKernel.K.«considerationCorrections».arr invoice
      if docs.size != 1 then continue
      let doc := docs[0]?.getD .null
      if !fields.any (fun key => doc.getObjValD key != .null) then continue
      let sourceId := TaxKernel.K.«invoiceId».str invoice
      if sourceId.isEmpty || TaxKernel.K.«originalInvoiceId».str doc != sourceId || doc.getObjValD TaxKernel.K.«correctedInvoiceDelivered».name != .bool true ||
          ![Lean.Json.null, .str "considerationChange"].contains (doc.getObjValD TaxKernel.K.«kind».name) then continue
      let mut record := invoice
      for key in fields do
        let value := doc.getObjValD key
        if value == .null then continue
        let prior := invoice.getObjValD key
        if prior != .null && prior != value then throw "5111 Art. 26, 41 und 110: conflicting performance dates or periods for the same original invoice"
        if prior == .null then record := record.setObjVal! key value
      if record != invoice then entries := entries.set! index record
    if entries != original then company := company.setObjVal! streamKey (.arr entries)
  if company == g.raw.getObjValD TaxKernel.K.«company».name then return g
  return { g with raw := g.raw.setObjVal! TaxKernel.K.«company».name company }

private def returnAuthority (g : CanonGlobal) : Except String Unit := do
  for party in [g.raw, g.raw.getObjValD TaxKernel.K.«company».name] do
    if ["country", "residenceCountry", "establishmentCountry", "vatAssessmentCountry"].any (fun key => !domesticPlace (party.getObjValD key) false) ||
        ["vatGroup", "vatGroupMember", "nonResident"].any (fun key => ![Lean.Json.null, .bool false].contains (party.getObjValD key)) then
      throw "5111 Vereinbarung Art. 5: ordinary assessment by the Liechtenstein authority not established"

private def sellerSite (g : CanonGlobal) (record : Lean.Json) (item : Supply) : Except String Supply := do
  if !statedSite record || (item.net == 0 && record.getObjValD TaxKernel.K.«invoicedDomesticVat».name == .null && !hasChange record) then return item
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  returnAuthority g
  if !domesticPlace (record.getObjValD TaxKernel.K.«supplierCountry».name) false || !domesticPlace (record.getObjValD TaxKernel.K.«vatAssessmentCountry».name) false ||
      (record.getObjValD TaxKernel.K.«supplierVatLiable».name == .bool false && TaxKernel.K.«vatRegistered».bool company) then
    throw "5111 Art. 18 und Vereinbarung Art. 5: identity or ordinary tax status of the LI seller not established"
  let ordinaryLi := ["placeOfSupply", "supplyCountry"].all (fun key => domesticPlace (record.getObjValD key) false) &&
    ["supplyValley", "supplyMunicipality"].all (fun key => record.getObjValD key == .null)
  if ordinaryLi then return item
  if hasChange record || record.getObjValD TaxKernel.K.«invoicedDomesticVat».name != .null then
    throw "5111 Art. 27 und 41: invoice liability or correction for the stated territory requires separate assessment"
  match priorLiability g with
  | .determined false _ => return item
  | _ => pure ()
  if !effectiveMethod company then throw "5111 Art. 36–37: special accounting in the stated territory not determined"
  let active ← ordinarySupplySite record
  if active && (TaxKernel.K.«inputs».arr company).any (fun source => !statedSite source && ["reverseCharge", "imported"].any (fun key => ![Lean.Json.null, .bool false].contains (source.getObjValD key))) then
    throw "5111 Art. 28–30: territorial input entitlement and allocation for the sales not established"
  if active then return item
  if !TaxKernel.K.«vatRegistered».bool company then throw "5111 Art. 10–14: registration and treatment of the valley transaction not established"
  return { item with net := 0 }

private def mealAssessment (g : CanonGlobal) : Except String (List Charge) := do
  let g ← linkedPerformance g
  let co := g.company
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  let authorityFacts := [g.raw, raw].any fun party => party.getObjValD TaxKernel.K.«vatAssessmentCountry».name != .null ||
    ["country", "residenceCountry", "establishmentCountry"].any (fun key => !domesticPlace (party.getObjValD key) false) ||
    ![Lean.Json.null, .bool false].contains (party.getObjValD TaxKernel.K.«nonResident».name)
  if authorityFacts && !(co.sales.isEmpty && co.inputs.isEmpty) then returnAuthority g
  let classify := fun (items : List Supply) (entries : Array Lean.Json) (sale : Bool) => items.zipIdx.mapM fun (item, index) => do
    let record := entries[index]?.getD .null
    if !sale && statedSite record then returnAuthority g
    let item ← if sale then sellerSite g record item else pure item
    if plantDelivery record || unresolvedPlant record then
      let validParty := fun (party : Lean.Json) => ["country", "residenceCountry", "establishmentCountry"].all (fun key => [Lean.Json.null, .str "LI"].contains (party.getObjValD key)) &&
        ["nonResident", "vatGroup", "vatGroupMember"].all (fun key => [Lean.Json.null, .bool false].contains (party.getObjValD key))
      if !validParty raw || !validParty g.raw || !effectiveMethod raw || (sale && ![Lean.Json.null, .bool false].contains (raw.getObjValD TaxKernel.K.«ownProduction».name)) ||
          (sale && ["farmer", "forester", "horticulturalGrower"].contains (TaxKernel.K.«supplierActivity».str raw) && raw.getObjValD TaxKernel.K.«ownProduction».name != .bool false) then
        throw "5111 Art. 18, 21, 25 und 41: ordinary domestic retailer, original price and treatment of the supply not established"
    if !mealFact item.good record && !plantDelivery record && !unresolvedPlant record then return item
    if !effectiveMethod raw || ["vatGroup", "vatGroupMember", "nonResident"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key)) then
      throw "5111 Art. 25: ordinary domestic food-service accounting not established"
    match mealClass item.good record (statedSite record) with
    | .ok good => return { item with good }
    | .error reason =>
      if !hasChange record && record.getObjValD TaxKernel.K.«invoicedDomesticVat».name == .null then
        if item.net == 0 || (!sale && ((record.getObjValD TaxKernel.K.«liVatDeductibleUseBp».name).getNat?.toOption == some 0 || (record.getObjValD TaxKernel.K.«businessUseBp».name).getNat?.toOption == some 0)) then return item
        if sale && saleTimed record then
          if (saleInYear g.year raw record item).toOption == some false then return item
        if !sale && invoiceTimed raw record then
          if (invoiceInYear g.year raw record).toOption == some false then return item
        if let .determined false _ := priorLiability g then return item
      throw reason
  let sales ← classify co.sales (TaxKernel.K.«sales».arr raw) true
  let inputs ← classify co.inputs (TaxKernel.K.«inputs».arr raw) false
  if (co.sales.zip sales).any (fun (original, assessed) => original.net != assessed.net) && inputs.any (fun item => item.net != 0) then
    let unresolved := "5111 Art. 28–30: territorial input entitlement and allocation for the sales not established"
    if ["vatRegistrationChanged", "vatMethodChanged"].any (fun key => ![Lean.Json.null, .bool false].contains (raw.getObjValD key)) then throw unresolved
    let invoices := TaxKernel.K.«inputs».arr raw
    for (item, index) in inputs.zipIdx do
      let invoice := invoices[index]?.getD .null
      if hasChange invoice || producerFacts invoice || item.net < 0 then throw unresolved
      if item.net != 0 then
        if !statedSite invoice && (invoice.getObjValD TaxKernel.K.«invoicedDomesticVat».name != .null || ![Lean.Json.null, .bool true].contains (invoice.getObjValD TaxKernel.K.«supplierVatLiable».name)) then throw unresolved
        let fraction ← (invoiceFraction g.year raw item invoice).mapError (fun msg => "5111 Vorsteuer: " ++ msg)
        if fraction.isNone then throw unresolved
  let lines ← withStatedVat { g with company := { co with sales, inputs } }
  if !effectiveMethod raw && !lines.isEmpty then
    let taxableSales := sales.any fun item => item.net > 0 && !item.exported && vat.classOf item.good != .exempt
    if taxableSales || lines.any (fun line => line.due != 0) then
      throw "5111 Art. 36–37: ordinary input/output accounting does not establish the amount under the stated method; applicable approved rates and consideration not established"
  let records := TaxKernel.K.«sales».arr raw ++ TaxKernel.K.«inputs».arr raw
  let shared := records.filter fun record => ["placeOfSupply", "supplyCountry"].any (fun key => record.getObjValD key == .str "CH") || record.getObjValD TaxKernel.K.«supplyValley».name != .null
  if shared.isEmpty then return lines
  return lines.map fun line => { line with statute := line.statute ++ "; Vereinbarung Art. 2 und 5; CH-MWSTG Art. 4 (gemeinsames Anwendungsgebiet)" ++
    (if shared.any (retailPlantAt true) && !line.statute.contains plantStatute then plantStatute else "") }

def withInvoiceNotes (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ (mealBasket g).2 ++
      (if g.entity != .company then [] else match mealAssessment g with
       | .error reason => [reason]
       | .ok _ => []) }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Mehrwertsteuer", covers := [.vat],
     run := fun args g prev =>
       (mealBasket g).1
       ++ (if g.entity == .company then (mealAssessment g).toOption.getD [] else []) }]

def absent : List Absent :=
  []

def notes : List String := ["LI 5111: Lilex Fassung 01.01.2025 (valid to 31.12.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the act's structure (EU/EEA standard exemptions), not quoted item by item"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then ["excise (Mineralölsteuer, Tabaksteuer, Biersteuer under the customs treaty with Switzerland (Swiss acts; not read)) not modelled in this pass"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 10810 } == 810
#guard vat.embedded { good := .food, amount := 10260 } == 260
#guard vat.embedded { good := .hotels, amount := 10380 } == 380
#guard vat.net { turnover := 100000, sales := [{ good := .other, net := 100000 }] } == 0

end LiGlobal.Consumption
