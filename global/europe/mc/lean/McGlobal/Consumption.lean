import McGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# MC 2025: Consumption family not reached (grade C)

* 5111 VAT (Code des taxes (TVA, art. A. 1 ff.)): tried legimonaco.mc not captured by the Internet Archive; would unlock: the Code des taxes text in force 2025 (legimonaco.mc)
* 5121 Excise duties (French excise regime applied by convention (CIBS, Légifrance blocked)): tried not reached in the P1 pass; would unlock: the excise act's 2025 rate articles


## 5111 VAT still grade C (pass 9)
* Monaco applies French VAT through its own Code des taxes (1963 customs union); the code was not fetched
* would unlock: Code des taxes sur le chiffre d'affaires, rate articles (Legimonaco)


## 5111 Taxe sur la valeur ajoutée (Monaco) (pass 13, grade A)
Source: Code des taxes sur le chiffre d'affaires (Monaco), legimonaco.mc, consolidated version dated 2025.01.01 as captured by the Internet Archive on 2025-05-13.
* art. 51: "Le taux normal de la taxe sur la valeur ajoutée est fixé à 20 %" (since 1 January 2014)
* art. 52-0 A 1°: 5,5 % on foodstuffs for human consumption (not confectionery, most chocolate products, margarines, caviar, alcoholic drinks); A 6°: books, including e-books; B: only the standing charge (abonnement) of electricity up to 36 kVA, gas and heat
* art. 56: 10 % on hotel accommodation (a), passenger transport (f), television subscriptions (h), sales for consumption on the premises and take-away prepared food, alcoholic drinks excepted (o, p)
* arts. 53 and 59: see medicinal product classification below; art. 95: 2,10 % on press publications
* art. 87 I (replaced from 1 January 2025 by the Ordonnance Souveraine n° 10.832): franchise for turnover of the previous year up to 85 000 euros (37 500 for services other than restaurants and accommodation)


## Franchise ordinaire pour les opérations nationales, 2025 et 2026
Code des taxes sur le chiffre d'affaires, art. 87 I, « Année civile précédente » :
« Chiffre d'affaires national total » 85 000 €, « prestations de services autres que les ventes à consommer
sur place et les prestations d'hébergement » 37 500 € ; « Année en cours » : 93 500 € / 41 250 €.
Art. 87 III : « pour les opérations intervenant à compter de la date de dépassement ».
Art. 41 : « arrondie à l'euro le plus proche » ; « la fraction d'euro égale à 0,50 étant comptée pour 1 ».
Art. 89 : chiffre d'affaires national hors taxe ; art. 90 : pas de déduction sous franchise.
Champ : entreprise ordinaire établie à Monaco, activité continue, ventes nationales de vêtements et services
de communication. Régimes particuliers, démarrage, option, déductions et opérations non classées non liquidés.
Code au 1er janvier 2025 et au 1er août 2026 ; OS 10.832 art. 1 ; OS 12.056 arts. 5–6.
Sources, empreintes et conditions : owners/MC/WHT_AND_VAT_FOLLOWUP.md.

Boissons alcooliques, 2025/2026 : convention fiscale franco-monégasque du 18 mai 1963, art. 16, « mêmes bases et aux mêmes tarifs ». Les catégories et tarifs sont publiés par la DGDDI pour chaque année ; la rubrique n'est pas liquidée. Voir owners/MC/EXCISE_ALCOHOL.md.

Énergie : Code des taxes sur le chiffre d’affaires, arts. 51 et 52-0 B ; OS 11.430 du 8 août 2025, art. 2 II, « périodes débutant à compter du 1er août 2025 ». Avant cette date, 5,5 % pour les abonnements de gaz naturel combustible en réseau et d’électricité en réseau à 36 kVA au plus par abonné et site ; 20 % sur la consommation et sur les abonnements ordinaires postérieurs. Même critère de période en 2026. Voir owners/MC/ENERGY_VAT.md.

Code des taxes sur le chiffre d’affaires, art. 59 : « soit remboursables aux assurés sociaux soit agréés à l'usage des établissements de soins » et « médicaments soumis à l'autorisation temporaire d'utilisation », 2,10 % ; art. 53 : « destinés à l'usage de la médecine humaine et faisant l'objet d'une autorisation de mise sur le marché […] qui ne sont pas visés par l'article 59 », 10 %. Spécialités ordinaires pour les années 2025 et 2026. Voir owners/MC/MEDICINE_PREFLIGHT.md.

Alimentation au détail et restauration : articles 51, 52-0 A 1° b–d et 56 o–p, années 2025 et 2026. Voir owners/MC/FOOD_SERVICE.md.

Transports intérieurs : articles 12 4°, 23 4-4°, 51 et 56 f), années 2025 et 2026. Voir owners/MC/TRANSPORT_VAT.md.
-/

namespace McGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Taxe sur la valeur ajoutée (Monaco)", standard := 2000, reduced := 1000, reduced2 := 550, superReduced := 210,
    classOf := fun gd => match gd with
      | .food | .nonAlcoholic | .water | .books => .reduced2
      | .restaurants | .hotels | .transport => .reduced
      | .newspapers | .medicines => .superReduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Code des taxes sur le chiffre d'affaires (version du 1er janvier 2025) art. 51 (20 %), 52-0 (5,5 %), 56 (10 %), 59 et 95 (2,10 %), 87 I (franchise: 85 000 euros)"

open Lean

structure DomesticSale where
  supply : Supply
  date : Option Nat
  service : Int

def optionalEuros (record : Json) (key : String) : Except String (Option Int) := do
  let some value := propVal record key | return none
  let .ok amount := value.getInt? | throw s!"{key}: whole euros required"
  if amount < 0 then throw s!"{key}: negative amount outside the ordinary calculation"
  return some amount

def domesticDate (year : Nat) (record : Json) : Except String (Option Nat) := do
  let some value := TaxKernel.K.«date».propVal record | return none
  let .str text := value | throw "supply date is not an ISO date"
  let [ys, ms, ds] := text.splitOn "-" | throw "supply date is not an ISO date"
  let some (actualYear, day) := parseIsoDate text | throw "invalid supply date"
  let month := ms.toNat?.getD 0
  let lengths := [31, if isLeapYear year then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
  unless ys.length == 4 && ms.length == 2 && ds.length == 2 && year == actualYear &&
      ds.toNat?.getD 0 ≤ lengths.getD (month - 1) 0 do throw "supply date outside the calendar period"
  return some day

def domesticSale (year : Nat) (record : Json) : Except String DomesticSale := do
  let .ok fields := record.getObj? | throw "supply object required"
  unless fields.toList.all (fun field => ["good", "net", "date", "export", "country"].contains field.1) do
    throw "additional supply classification not assessed"
  unless [PropRead.absent, .flag false].contains (TaxKernel.K.«export».readFlag record) &&
      [PropRead.absent, .text "MC"].contains (TaxKernel.K.«country».readText record) do
    throw "non-domestic supply or place of supply not assessed"
  let some net ← optionalEuros record "net" | throw "net price required"
  let good ← match TaxKernel.K.«good».readText record with
    | .text "clothing" => pure Good.clothing
    | .text "communication" => pure Good.communication
    | _ => throw "goods, services or statutory treatment outside the classified domestic supplies"
  return { supply := { good, net }, service := if good == .communication then net else 0,
           date := ← domesticDate year record }

def exceedsCurrent (total services : Int) : Bool := total > 93500 || services > 41250

def saleNet (sales : List DomesticSale) : Int := isum (sales.map (·.supply.net))
def servicesNet (sales : List DomesticSale) : Int := isum (sales.map (·.service))

def ordinarySupplies (sales : List DomesticSale) (unclassified : Int) : Except String (List Supply) := do
  let allSales := sales.map (·.supply)
  if !exceedsCurrent (saleNet sales + unclassified) (servicesNet sales + unclassified) then return []
  if sales.all (fun sale => exceedsCurrent sale.supply.net sale.service) then return allSales
  if sales.length > 1 && sales.any (·.date.isNone) then throw "dates needed to establish the date of crossing"
  let ordered := sales.mergeSort fun left right => left.date.getD 0 ≤ right.date.getD 0
  let mut total := 0
  let mut services := 0
  let mut liable := #[]
  for day in ordered.splitBy (fun left right => left.date == right.date) do
    total := total + saleNet day
    services := services + servicesNet day
    if exceedsCurrent total services then liable := liable ++ (day.map (·.supply)).toArray
    else if exceedsCurrent (total + unclassified) (services + unclassified) then
      throw "composition and dates of unitemised turnover required"
  return liable.toList

def ordinaryDue (taxable : List Supply) : Except String Int := do
  let products := taxable.map fun sale => vat.rateOf sale.good * sale.net
  let rounded := products.map fun amount => (amount + 5000) / 10000
  let residuals := products.zipWith (fun amount units => amount - units * 10000) rounded
  unless isum (residuals.map (max 0)) < 5000 && isum (residuals.map (min 0)) ≥ -5000 do
    throw "VAT filing periods needed for statutory return rounding"
  return isum rounded

def franchiseResult (person : CanonGlobal) : Except String (Option Charge) := do
  if person.entity != .company then return none
  let company := (TaxKernel.K.«company».propVal person.raw).getD Json.null
  let some records := TaxKernel.K.«sales».propVal company | return none
  let .arr items := records | throw "sales list required"
  if items.isEmpty then return none
  for obj in [company, person.raw] do
    for key in ["establishmentCountry", "country"] do
      unless [PropRead.absent, .text "MC"].contains (readKey obj key readStrVal) do
        throw "establishment outside Monaco or not classified"
    for key in ["businessStartedOn", "businessPeriods", "vatElectionDate", "vatRegime", "consumptionTaxTreatment", "supplyCategory"] do
      if (propVal obj key).isSome then throw s!"{key}: special or partial-year treatment not assessed"
    for key in ["vatElected", "newBusiness", "authorOrPerformer", "capitalDisposal"] do
      unless [PropRead.absent, .flag false].contains (readKey obj key readBoolVal) do
        throw s!"{key}: special treatment not assessed"
  unless [none, some (Json.arr #[])].contains (TaxKernel.K.«flags».propVal company) do throw "company regime flags not classified"
  let sales ← items.toList.mapM (domesticSale person.year)
  let total ← optionalEuros company "previousDomesticTurnover"
  let services ← optionalEuros company "previousDomesticServiceTurnover"
  if let some prior := total then
    if services.getD 0 > prior then throw "prior national services exceed prior national total"
  let priorHigh := total.getD 0 > 85000 || services.getD 0 > 37500
  let priorSmall := match total with
    | some prior => prior ≤ 85000 && services.getD prior ≤ 37500
    | none => false
  let accounted ← optionalEuros company "turnover"
  let itemised := saleNet sales
  if let some annual := accounted then
    if annual != 0 && annual < itemised then throw "annual turnover below itemised sales"
  let supplied := sales.map (·.supply)
  let remainder := max 0 (accounted.getD itemised - itemised)
  let taxable ← if priorHigh then pure supplied else do
    let covered ← ordinarySupplies sales remainder
    if !priorSmall && isum (covered.map (·.net)) != itemised then throw "prior qualifying national total or services turnover required"
    pure covered
  let fullFranchise := priorSmall && !exceedsCurrent (itemised + remainder) (servicesNet sales + remainder)
  if !fullFranchise && ![none, some (Json.arr #[])].contains (TaxKernel.K.«inputs».propVal company) then
    throw "input VAT entitlement and deduction dates not assessed"
  if remainder > 0 && taxable.any (fun sale => (vat.rateOf sale.good * sale.net) % 10000 != 0) then
    throw "unitemised turnover and VAT filing periods not classified"
  let due ← ordinaryDue taxable
  return some (charge .vat vat.name itemised id (fun _ => due) (eventTag := some .supplies) (bearer := .consumer)
    (statute := "Code des taxes sur le chiffre d'affaires, arts. 41, 51 et 87–91"))

def franchiseCharges (person : CanonGlobal) : List Charge :=
  (franchiseResult person).toOption.join.toList

def franchiseNotes (person : CanonGlobal) : List String :=
  match franchiseResult person with
  | .error reason => ["5111 business VAT not computed: " ++ reason]
  | .ok _ => []

def alcoholExciseNotes (entity : CanonGlobal) : List String :=
  let beverage := fun kind => kind == Good.beer || kind == Good.wine || kind == Good.spirits
  if entity.consumption.any (fun item => beverage item.good) ||
      (entity.entity == .company && (entity.company.sales ++ entity.company.inputs).any (fun item => beverage item.good)) then
    ["5121 Alcohol excise not computed: the beverage classification, physical basis and applicable release or retail assessment are not priced."]
  else []

private def energyGood (good : Good) : Bool := good == .electricity || good == .gas

private def energyPreAugust (year : Nat) (record : Json) : Except String Bool := do
  let some value := TaxKernel.K.«supplyPeriodStart».propVal record | throw "subscription period start required"
  let .str stamp := value | throw "invalid subscription period start"
  let some (periodYear, _) := parseIsoDate stamp | throw "invalid subscription period start"
  unless 2025 ≤ periodYear && periodYear ≤ year do throw "subscription period outside supported years"
  let .ok (some _) := domesticDate periodYear (record.setObjVal! TaxKernel.K.«date».name value) | throw "invalid subscription period start"
  return stamp < "2025-08-01"

private def domesticPurchase (person : CanonGlobal) (record : Json) (spend : Spend) : Except String Unit := do
  let _ ← domesticDate person.year record
  let place := TaxKernel.K.«supplyCountry».readText record
  let imported := TaxKernel.K.«imported».readFlag record
  unless [PropRead.absent, .text "MC"].contains place && [PropRead.absent, .flag false].contains imported &&
      !(strList person.raw "importedGoods").contains spend.good.name do
    throw "domestic supply not established"
  return ()

private def energyRate (person : CanonGlobal) (record : Json) (spend : Spend) : Except String Int := do
  let component := TaxKernel.K.«sub».readText record
  if component == .text "meteredSupply" then return vat.standard
  if component == .absent && ["supplyPeriodStart", "siteSubscribedKVA", "networkDelivered", "gasType"].all
      (fun key => (propVal record key).isNone) then return vat.standard
  let mixed := component == .absent || component == .text "mixedBill"
  unless mixed || component == .text "standingCharge" do throw "energy component classification not established"
  let network := TaxKernel.K.«networkDelivered».readFlag record
  if network == .flag false then return vat.standard
  let capacity := TaxKernel.K.«siteSubscribedKVA».propVal record
  if spend.good == .electricity then
    if let some (.num power) := capacity then
      if (36 : JsonNumber) < power then return vat.standard
  unless ← energyPreAugust person.year record do return vat.standard
  let splitReason := "split of standing charge and consumption required"
  unless network == .flag true do throw (if mixed then splitReason else "network delivery not established")
  if spend.good == .electricity then
    let some (.num power) := capacity |
      throw (if mixed then splitReason else "aggregate subscribed kVA at the site required")
    unless 0 < power.mantissa do throw "positive aggregate subscribed kVA at the site required"
  else
    unless TaxKernel.K.«gasType».readText record == .text "combustibleNaturalGas" do
      throw (if mixed then splitReason else "combustible natural gas classification required")
  if mixed then throw splitReason
  return vat.reduced2

private def medicineRate (record : Json) : Except String Int := do
  let text := fun key => readKey record key readStrVal
  let flag := fun key => readKey record key readBoolVal
  unless text "medicalUse" == .text "human" do throw "human medicinal use not established"
  let kind := text "sub"
  if flag "temporaryUseAuthorised" == .flag true && [PropRead.absent, .text "proprietaryMedicine"].contains kind then
    return vat.superReduced
  unless kind == .text "proprietaryMedicine" do throw "specialty classification not established"
  unless flag "marketingAuthorised" == .flag true do throw "marketing authorisation not established"
  let reimbursable := flag "socialInsuranceReimbursable"
  let facility := flag "careFacilityApproved"
  if reimbursable == .flag true || facility == .flag true then return vat.superReduced
  unless reimbursable == .flag false && facility == .flag false do throw "reimbursability or care-establishment approval not established"
  unless flag "temporaryUseAuthorised" == .flag false do throw "temporary-use status not established"
  return vat.reduced

private def retailProduct (record : Json) : Bool :=
  ["caviar", "margarine", "retailCaviar", "retailMargarine", "retailCocoaBeans"].contains (TaxKernel.K.«sub».str record)

private def retailRate (record : Json) : Except String Int := do
  unless [PropRead.absent, .text "food"].contains (TaxKernel.K.«supplyCategory».readText record) do
    throw "retail food supply classification inconsistent"
  match TaxKernel.K.«sub».str record with
  | "retailCaviar" | "retailMargarine" => return vat.standard
  | "retailCocoaBeans" => return vat.reduced2
  | _ => throw "retail product sale or prepared meal not distinguished"

private def restaurantRate (record : Json) : Except String Int := do
  let category := TaxKernel.K.«supplyCategory».readText record
  let alcohol := category == .text "alcohol"
  unless alcohol || [PropRead.absent, .text "food", .text "catering"].contains category do
    throw "restaurant supply classification not established"
  match TaxKernel.K.«sub».readText record with
  | .absent => return if alcohol then vat.standard else vat.reduced
  | .text "mixedUnallocatedBill" => throw "meal and beverage price allocation required"
  | .text "servedFermentedAlcohol" | .text "servedIntermediateAlcohol" | .text "servedSpirits" =>
    unless alcohol || category == .absent do throw "inconsistent beverage classification"
    return vat.standard
  | .text "servedBeer" | .text "servedWine" =>
    unless alcohol do throw "alcoholic status of served beverage required"
    return vat.standard
  | .text "onPremisesPreparedMeal" | .text "servedPlainWater" | .text "servedPlainSparklingWater"
  | .text "servedSweetenedCola" | .text "servedSweetenedStillDrink" | .text "servedFlavouredWater"
  | .text "servedDietCola" | .text "servedCoffee" =>
    if alcohol then throw "inconsistent meal or beverage classification"
    return vat.reduced
  | .text "deliveryOnly" | .text "takeawayOnly" =>
    if alcohol then return vat.standard
    throw "classification as food prepared for immediate consumption required"
  | _ => throw "restaurant supply classification not established"

private def transportRate (record : Json) : Except String Int := do
  unless ["departureCountry", "arrivalCountry"].all (fun key =>
      [PropRead.absent, .text "MC"].contains (readKey record key readStrVal)) do
    throw "domestic route not established"
  let category := TaxKernel.K.«supplyCategory».readText record
  let declaredPassenger := [PropRead.text "passengerTransport", .text "publicPassengerTransport"].contains category
  let kind := TaxKernel.K.«sub».readText record
  let patient := TaxKernel.K.«sickOrInjuredPassenger».readFlag record
  let vehicle := TaxKernel.K.«vehicleAdaptedForPatientTransport».readFlag record
  let operator := TaxKernel.K.«medicalTransportProviderApproved».readFlag record
  let evidence := [patient, vehicle, operator]
  let medical := kind == .text "ambulanceTransfer"
  match kind with
  | .text "domesticOrdinaryRoadFreight" | .text "domesticHouseholdRemovals" =>
    unless category == .absent && evidence.all (· == .absent) do throw "inconsistent goods carriage classification"
    return vat.standard
  | .absent | .text "domesticUrbanBusFare" | .text "domesticSuburbanFare"
  | .text "domesticIntercityFare" | .text "domesticLicensedTaxiFare" | .text "ambulanceTransfer" =>
    unless declaredPassenger || category == .absent || (medical && category == .text "healthService") do
      throw "inconsistent passenger carriage classification"
    let fare := declaredPassenger || (kind != .absent && !medical)
    if medical || evidence.any (· != .absent) then
      if evidence.all (· == .flag true) then return 0
      if fare && evidence.contains (.flag false) then return vat.reduced
      throw "medical transport exemption or ordinary passenger-only fare not established"
    unless fare do throw "passenger or goods transport classification required"
    return vat.reduced
  | _ => throw "transport classification or route-specific treatment not established"

private def classifiedGood (good : Good) : Bool := energyGood good || good == .medicines || good == .restaurants || good == .food || good == .transport

private def classifiedLine (person : CanonGlobal) (record : Json) (spend : Spend) : Except String Int := do
  if !classifiedGood spend.good || (spend.good == .food && !retailProduct record) then return vat.embedded spend
  let kind := match spend.good with
    | .transport => "transport"
    | .restaurants => "restaurant"
    | .food => "food"
    | .medicines => "medicine"
    | _ => "energy"
  let calculate : Except String Int := do
    let some amount := TaxKernel.K.«amount».propVal record | throw s!"gross {kind} amount not established"
    unless amount.getInt?.toOption == some spend.amount && spend.amount ≥ 0 do throw s!"ordinary positive or zero whole-euro {kind} amount required"
    domesticPurchase person record spend
    let rate ← match spend.good with
      | .transport => transportRate record
      | .restaurants => restaurantRate record
      | .food => retailRate record
      | .medicines => medicineRate record
      | _ => energyRate person record spend
    return divR .down (spend.amount * rate) (BP + rate)
  calculate.mapError fun reason => s!"5111 {kind} basket not computed: {reason}"

private def classifiedBasketResult (person : CanonGlobal) : Except String (Option Charge) := do
  if person.consumption.isEmpty then return none
  let ordinary := vat.basketCharge person.consumption vatStatute
  -- National, 2025/2026, Code des taxes, art. 41:
  -- « liquidée au vu des déclarations souscrites par les assujettis ».
  -- A household purchase basket does not establish a taxable person's declaration period.
  -- Art. 51: « Le taux normal de la taxe sur la valeur ajoutée est fixé à 20 % ».
  unless person.consumption.any (fun spend => classifiedGood spend.good) do
    return some { ordinary with
      statute := vatStatute ++ "; art. 41 : liquidation sur déclarations des assujettis ; le panier de consommation ne précise pas les périodes déclaratives." }
  let raw := (TaxKernel.K.«consumption».arr person.raw).toList
  unless raw.length == person.consumption.length do throw "5111 basket not computed: classified purchase lines do not correspond"
  let dues ← (person.consumption.zip raw).mapM fun (spend, record) => classifiedLine person record spend
  let due := dues.sum
  let energy := if person.consumption.any (fun spend => energyGood spend.good) then "; énergie : art. 51 et 52-0 B ; OS 11.430, art. 2 (début de la période d’abonnement)." else ""
  let medicine := if person.consumption.any (fun spend => spend.good == .medicines) then "; médicaments : art. 53 et 59 (autorisation et classement)." else ""
  let meals := if (person.consumption.zip raw).any (fun (spend, record) => spend.good == .restaurants || (spend.good == .food && retailProduct record)) then "; alimentation et restauration : art. 51, 52-0 A 1° et 56 o-p." else ""
  let transport := if person.consumption.any (fun spend => spend.good == .transport) then "; transports : art. 12 4°, 23 4-4°, 51 et 56 f)." else ""
  return some { ordinary with gross := due, due, statute := vatStatute ++ energy ++ medicine ++ meals ++ transport }

def classifiedBasketCharges (person : CanonGlobal) : List Charge := (classifiedBasketResult person).toOption.join.toList

def classifiedBasketNotes (person : CanonGlobal) : List String :=
  if !person.consumption.any (fun spend => classifiedGood spend.good) then [] else match classifiedBasketResult person with
  | .error reason => [reason]
  | .ok _ => []

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Taxe sur la valeur ajoutée (Monaco) (pass 13)", covers := [.vat],
     run := fun args g prev =>
       classifiedBasketCharges g
       ++ franchiseCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["MC 5111 pass 13: Legimonaco, Code des taxes sur le chiffre d'affaires, version du 1er janvier 2025, via the Internet Archive 2025-05-13 (`mc/law/code_taxes_ca_v20250101_wb20250513.xml`) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (alcoholExciseNotes g).isEmpty then (if !g.consumption.isEmpty || g.entity == .company then ["5121 Excise duties: not modelled (grade C: not reached in the P1 pass)"] else []) else alcoholExciseNotes g)
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["health, education, residential rent, financial services and insurance taken as exempt from the code's structure (the exemption articles were not read item by item)"] else [])
  ++ classifiedBasketNotes g
  ++ franchiseNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .food, amount := 10550 } == 550
#guard vat.embedded { good := .restaurants, amount := 11000 } == 1000
#guard vat.embedded { good := .newspapers, amount := 10210 } == 210
#guard vat.embedded { good := .health, amount := 10000 } == 0
#guard !exceedsCurrent 93500 41250 && exceedsCurrent 93501 0 && exceedsCurrent 50000 41251

end McGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/code_taxes_ca_v20250101_wb20250513.txt: "exigible avant cette date : article 5, II, B de l'ordonnance n° 4.199 du 20 février 2013 . Le taux normal de la taxe sur la valeur ajoutée est fixé à 20 %. B. - Taux réduit 🔗 Copier le texte", quoted): standard rate 20 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 200,000, and a tax-inclusive price of 1,200,000 holds 200,000
#guard McGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 200000
#guard McGlobal.Consumption.vat.embedded { good := .other, amount := 1200000 } == 200000
-- B3 statute tests: end
