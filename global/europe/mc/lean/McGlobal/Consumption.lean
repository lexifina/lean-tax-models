import McGlobal.Pit
import TaxKernel.Global2

/-!
# MC 2025: Consumption family not reached (incomplete)

* 5111 VAT (Code des taxes (TVA, art. A. 1 ff.)): tried legimonaco.mc not captured; would unlock: the Code des taxes text in force 2025 (legimonaco.mc)
* 5121 Excise duties (French excise regime applied by convention): tried not reached; would unlock: the excise act's 2025 rate articles


## 5111 VAT still incomplete
* Monaco applies French VAT through its own Code des taxes (1963 customs union); the code was not fetched
* would unlock: Code des taxes sur le chiffre d'affaires, rate articles (Legimonaco)


## 5111 Taxe sur la valeur ajoutée (Monaco)
Source: Code des taxes sur le chiffre d'affaires (Monaco), legimonaco.mc, consolidated version dated 2025.01.01 as captured by copy of 2025-05-13.
* art. 51: "Le taux normal de la taxe sur la valeur ajoutée est fixé à 20 %" (since 1 January 2014)
* art. 52-0 A 1°: 5,5 % on foodstuffs for human consumption (not confectionery, most chocolate products, margarines, caviar, alcoholic drinks); A 6°: books, including e-books; B: only the standing charge (abonnement) of electricity up to 36 kVA, gas and heat
* art. 56: 10 % on hotel accommodation (a), passenger transport (f), television subscriptions (h), sales for consumption on the premises and take-away prepared food, alcoholic drinks excepted (o, p)
* art. 59: 2,10 % on medicines reimbursable to the insured (art. 53: 10 % on the others); art. 95: 2,10 % on press publications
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
Sources, empreintes et conditions

Boissons alcooliques, 2025/2026 : convention fiscale franco-monégasque du 18 mai 1963, art. 16, « mêmes bases et aux mêmes tarifs ». Les catégories et tarifs sont publiés par la DGDDI pour chaque année ; la rubrique n'est pas liquidée. Voir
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
  let some value := propVal record "date" | return none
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
  unless [PropRead.absent, .flag false].contains (readKey record "export" readBoolVal) &&
      [PropRead.absent, .text "MC"].contains (readKey record "country" readStrVal) do
    throw "non-domestic supply or place of supply not assessed"
  let some net ← optionalEuros record "net" | throw "net price required"
  let good ← match readKey record "good" readStrVal with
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
  let company := (propVal person.raw "company").getD Json.null
  let some records := propVal company "sales" | return none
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
  unless [none, some (Json.arr #[])].contains (propVal company "flags") do throw "company regime flags not classified"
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
  if !fullFranchise && ![none, some (Json.arr #[])].contains (propVal company "inputs") then
    throw "input VAT entitlement and deduction dates not assessed"
  if remainder > 0 && taxable.any (fun sale => (vat.rateOf sale.good * sale.net) % 10000 != 0) then
    throw "unitemised turnover and VAT filing periods not classified"
  let due ← ordinaryDue taxable
  return some (charge .vat vat.name itemised id (fun _ => due) (event := "supplies") (bearer := .consumer)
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

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Taxe sur la valeur ajoutée (Monaco) (13)", covers := [.vat],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ franchiseCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["MC 5111 Legimonaco, Code des taxes sur le chiffre d'affaires, version du 1er janvier 2025, via copy of 2025-05-13"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (alcoholExciseNotes g).isEmpty then (if !g.consumption.isEmpty || g.entity == .company then ["5121 Excise duties: not modelled (incomplete: not reached)"] else []) else alcoholExciseNotes g)
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["health, education, residential rent, financial services and insurance taken as exempt from the code's structure (the exemption articles were not read item by item)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .medicines) then ["medicines taken at 2,10 % (art. 59: reimbursable); non-reimbursable medicines are at 10 % (art. 53)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas) then ["electricity and gas at 20 %: the 5,5 % of art. 52-0 B applies to the standing charge only, which the basket does not separate"] else [])
  ++ franchiseNotes g

#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .food, amount := 10550 } == 550
#guard vat.embedded { good := .restaurants, amount := 11000 } == 1000
#guard vat.embedded { good := .newspapers, amount := 10210 } == 210
#guard vat.embedded { good := .health, amount := 10000 } == 0
#guard !exceedsCurrent 93500 41250 && exceedsCurrent 93501 0 && exceedsCurrent 50000 41251

end McGlobal.Consumption
