import MeGlobal.Pit

/-!
# ME 2025: Porez na dodatu vrijednost (5111); excises not modelled

Source: PwC Worldwide Tax Summaries, Montenegro, Corporate - Other taxes, accessed 2025-07-18 (archived copy).
* VAT 21 %; 15 %: books, qualifying serial publications, some hospitality and accommodation; 7 %: bread, flour, milk and dairy, schoolbooks, medicines, orthopaedic / prosthetic devices, public transport
* registration: turnover > EUR 30 000 in the last 12 months (PwC page reviewed 15 July 2025)

Business registration in 2025 and 2026: Zakon o porezu na dodatu vrijednost čl. 42(3), 55, 56. Even below the small-supplier ceiling: ‘Poreski organ, na osnovu pismenog zahtjeva, donosi rješenje o upisu u registar za plaćanje PDV za period koji ne može biti kraći od tri godine.’ Effective status, not a pending application. Sources and dated amendments
National water classification for 2025 and 2026: ZPDV čl. 24a(1)(5) ‘vode za piće, osim flaširane’; Pravilnik 117/24 čl. 8 ‘voda koja se isporučuje vodovodnom mrežom’, applied from 1 January 2025 (čl. 23). Both rates and scope
National press VAT: ZPDV čl. 24a(1)(6) ‘dnevne i periodične štampe, osim štampe koja u cjelini ili većim dijelom uključuje reklamne sadržaje’ (7%); čl. 24a(2)(1) ‘knjiga, monografskih i serijskih publikacija’ (15%); otherwise čl. 24 ‘opštoj stopi od 21%’. Pravilnik 117/24 čl. 9 and 16; 28/25 čl. 3 expands print frequency from 27 March 2025. Both year keys
National retail food VAT, 2025 and 2026: ZPDV čl. 24a(1)(1) ‘po sniženoj stopi od 7% … osnovnih proizvoda za ljudsku ishranu’; Pravilnik 117/24 čl. 2, 23 defines bread and flour, specified milk products, labelled infant formula, edible fats/oils, meat, eggs and sugar. Other ordinary taxable retail supplies: ZPDV čl. 24 ‘po opštoj stopi od 21%’. See for scope and original provisions.
National domestic restaurant service, 2025 and 2026: ZPDV čl. 24a(2)(3) ‘po sniženoj stopi od 15% … usluga pripremanja i usluživanja hrane, pića i napitaka … u objektima za pružanje ugostiteljskih usluga’. The statutory exclusions take čl. 24 ‘po opštoj stopi od 21%’; Pravilnik 117/24 čl. 18 identifies alcoholic and sweetened/flavoured drinks. Input representation expenses: čl. 37(5)(2) ‘ne smije odbiti … izdataka za reprezentaciju’. See for versions, conditions and sources.
National transport VAT, 2025 and 2026: ZPDV čl. 24a(1)(7) ‘po sniženoj stopi od 7% … usluga javnog prevoza putnika i njihovog ličnog prtljaga’; Pravilnik 117/24 čl. 10. Ordinary domestic commercial road freight, not connected with imports, exports or an exemption: čl. 24 ‘po opštoj stopi od 21%’. Taxable domestic road passenger portion only (former čl. 17(4)(2); čl. 17b from 6 February 2026). See
-/

namespace MeGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Porez na dodatu vrijednost", standard := 2100, reduced := 1500, reduced2 := 700, threshold := 30000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .books | .hotels | .restaurants => .reduced
      | .newspapers | .medicines | .transport => .reduced2
      | _ => .standard }

def vatStatute : String := "Zakon o porezu na dodatu vrijednost (21 %, 15 %, 7 %; registration above 30 000 EUR)"

def businessVat (company : Company) (registered : Bool) : Charge :=
  if registered && company.turnover ≤ vat.threshold then
    let deductible := divR .down (vat.inputTax company.inputs * vat.proRataBp company.sales) BP
    charge .vat vat.name (isum (company.sales.map (·.net))) id (fun _ => vat.outputTax company.sales - deductible)
      (event := "supplies") (bearer := .consumer)
      (statute := "Zakon o porezu na dodatu vrijednost čl. 24, 24a, 37–38, 42(3), 55, 56: effective VAT registration for the supplies")
  else vat.businessCharge company vatStatute

def waterClass (raw : Lean.Json) : Option RateClass :=
  match strField raw "sub" with
  | "mainsDrinkingWater" => some .reduced2
  | "bottled" | "bottledWater" => some .standard
  | _ => none

def pressClass (context : CanonGlobal) (raw : Lean.Json) : Option RateClass := do
  let lineDate := (context.raw.getObjVal? "date").toOption
  let year := (lineDate.bind fun value => value.getStr?.toOption.bind dateYear?).getD context.year
  let date ← match (raw.getObjVal? "date").toOption.orElse (fun _ => lineDate) with
    | none => some none
    | some (.str text) => if validDate text && dateYear? text == some year then some (dateKey? text) else none
    | _ => none
  let subtype ← match (raw.getObjVal? "sub").toOption with
    | none => some ""
    | some (.str text) => some text
    | _ => none
  match subtype with
  | "dailyEditorial" | "weeklyEditorial" | "internetPublication" => return .reduced2
  | "numberedIssnSerial" => return .reduced
  | "advertisingNonSerial" => return .standard
  | "" | "monthlyEditorial" | "monthlyNonSerialEditorial" =>
    if year == 2026 || date.any (· ≥ 20250327) then return .reduced2
    if subtype == "monthlyNonSerialEditorial" && date.isSome then return .standard
    none
  | _ => none

def foodClass (raw : Lean.Json) : Option RateClass :=
  match strField raw "sub" with
  | "ordinaryWheatBread" | "wheatFlour" | "ryeFlour" | "buckwheatFlour" | "pasteurisedCowMilk"
  | "plainCowYogurt" | "plainKefir" | "labelledInfantMilkFormula" | "lard" | "sunflowerOil" | "oliveOil"
  | "freshBeef" | "plainMincedBeef" | "freshFish" | "chilledFish" | "freshShellEggs" | "caneSugarCubes"
  | "crystalBeetSugar" => some .reduced2
  | "sweetenedYogurt" | "flavouredYogurt" | "marinatedBeef" | "tableSalt" | "freshEatingOranges"
  | "coffeeGreen" | "coffeeRoasted" | "coffeeExtract" => some .standard
  | _ => none

def vatGroup (good : Good) (raw : Lean.Json) : Good :=
  if good != .nonAlcoholic then good else
  match strField raw "sub" with
  | "milk" | "yogurt" | "kefir" | "pasteurisedCowMilk" | "plainCowYogurt" | "plainKefir"
  | "labelledInfantMilkFormula" | "sweetenedYogurt" | "flavouredYogurt" => .food
  | _ => good

def restaurantClass (raw : Lean.Json) : Option RateClass :=
  match (raw.getObjVal? "sub").toOption with
  | none => some .reduced
  | some (.str subtype) => match subtype with
    | "" | "onPremisesPreparedMeal" | "servedPlainWater" | "servedPlainSparklingWater" => some .reduced
    | "servedBeer" | "servedWine" | "servedFermentedAlcohol" | "servedIntermediateAlcohol" | "servedSpirits" | "servedSweetenedCola" | "servedSweetenedStillDrink" | "servedFlavouredWater" | "servedDietCola" | "servedCoffee" => some .standard
    | _ => none
  | _ => none

def representationInput (item : Supply) (record : Lean.Json) : Bool :=
  item.good == .restaurants && boolField record "meRepresentationExpense"

def transportClass (record : Lean.Json) : Option RateClass :=
  match (record.getObjVal? "sub").toOption with
  | none => some .reduced2
  | some (.str subtype) => match subtype with
    | "" | "domesticUrbanBusFare" | "domesticSuburbanFare" | "domesticIntercityFare" | "domesticLicensedTaxiFare" | "accompaniedPersonalBaggageFare" | "allocatedDomesticPublicRoadLeg" => some .reduced2
    | "domesticOrdinaryRoadFreight" | "domesticHouseholdRemovals" => some .standard
    | _ => none
  | _ => none

def productVat (context : CanonGlobal) (raw : Lean.Json) (good : Good) : Option Vat := do
  let rateClass ← match vatGroup good raw with
    | .transport => transportClass raw
    | .restaurants => restaurantClass raw
    | .food => foodClass raw
    | .water => waterClass raw
    | .newspapers => pressClass context raw
    | _ => some (vat.classOf good)
  return { vat with classOf := fun _ => rateClass }

def itemRecord (raw : Lean.Json) (key : String) (index : Nat) : Lean.Json :=
  ((arrField raw key)[index]?).getD Lean.Json.null

def waterStatute : String := "Zakon o porezu na dodatu vrijednost čl. 24, 24a(1)(5), (3), Pravilnik 117/24 čl. 8: drinking water supplied through the water network; ordinary bottled water at the standard rate"

def productStatute (water press food restaurant transport : Bool) : String :=
  let provision := "Zakon o porezu na dodatu vrijednost čl. 24, 24a(1)(6), (2)(1); Pravilnik 117/24 čl. 9, 16, 23; 28/25 čl. 3: press and serial publications"
  let provisions := (if water then [waterStatute] else []) ++ (if press then [provision] else []) ++
    (if food then ["Zakon o porezu na dodatu vrijednost čl. 24, 24a(1)(1); Pravilnik 117/24 čl. 2, 23: basic foods for human consumption"] else [])
  let provisions := if restaurant then provisions ++ ["Zakon o porezu na dodatu vrijednost čl. 24, 24a(2)(3); Pravilnik 117/24 čl. 18: preparation and service on hospitality premises"] else provisions
  let provisions := if transport then provisions ++ ["ZPDV čl. 24, 24a(1)(7); Pravilnik 117/24 čl. 10: public passenger fares and personal luggage, distinct from ordinary domestic freight"] else provisions
  String.intercalate "; " provisions

def basketMaterial (context : CanonGlobal) (good : Good) : Bool :=
  context.consumption.zipIdx.any fun (item, index) => item.amount > 0 && vatGroup item.good (itemRecord context.raw "consumption" index) == good

def productBasket (context : CanonGlobal) : List Charge :=
  let basket := context.consumption
  let press := basketMaterial context .newspapers
  let water := basketMaterial context .water
  let food := basketMaterial context .food
  let restaurant := basketMaterial context .restaurants
  let transport := basketMaterial context .transport
  if basket.isEmpty then [] else
  if !(water || press || food || restaurant || transport) then [vat.basketCharge basket vatStatute] else
  let known := basket.zipIdx.filterMap fun (item, index) => do
    if (press || food || restaurant || transport) && item.amount == 0 then none else
    let schedule ← productVat context (itemRecord context.raw "consumption" index) item.good
    return (item.amount, schedule.embedded item)
  if known.isEmpty then [] else
  [charge .vat vat.name (isum (known.map Prod.fst)) id (fun _ => isum (known.map Prod.snd))
    (event := "basket") (bearer := .consumer) (statute := productStatute water press food restaurant transport)]

def materialSupply (good : Good) (item : Supply) (record : Lean.Json) (sale : Bool) : Bool :=
  vatGroup item.good record == good && item.net != 0 && !(sale && item.exported)

def uncertainSettlement (context : CanonGlobal) (good : Good) : Bool :=
  let company := context.company
  let raw := context.raw.getObjValD "company"
  let unknown := fun (key : String) (items : List Supply) (sale : Bool) => items.zipIdx.any fun (item, index) =>
    let record := itemRecord raw key index
    materialSupply good item record sale && (sale || !representationInput item record) && (productVat context record item.good).isNone
  context.entity == .company && !company.sales.isEmpty && (company.turnover > vat.threshold || boolField raw "vatRegistered") &&
    (unknown "sales" company.sales true || unknown "inputs" company.inputs false)

def productBusiness (context : CanonGlobal) : List Charge :=
  let company := context.company
  if context.entity != .company || company.sales.isEmpty then [] else
  let raw := context.raw.getObjValD "company"
  let registered := boolField raw "vatRegistered"
  let present := fun (good : Good) (key : String) (items : List Supply) (sale : Bool) =>
    items.zipIdx.any fun (item, index) => materialSupply good item (itemRecord raw key index) sale
  let material := fun good => present good "sales" company.sales true || present good "inputs" company.inputs false
  let water := material .water
  let press := material .newspapers
  let food := material .food
  let restaurant := material .restaurants
  let transport := material .transport
  if (company.turnover ≤ vat.threshold && !registered) || !(water || press || food || restaurant || transport) then
    [businessVat company registered] else
  if uncertainSettlement context .water || uncertainSettlement context .newspapers || uncertainSettlement context .food || uncertainSettlement context .restaurants || uncertainSettlement context .transport then [] else
  let output := isum (company.sales.zipIdx.map fun (item, index) =>
    ((productVat context (itemRecord raw "sales" index) item.good).getD vat).outputTax [item])
  let input := isum (company.inputs.zipIdx.map fun (item, index) =>
    let record := itemRecord raw "inputs" index
    if representationInput item record then 0 else ((productVat context record item.good).getD vat).inputTax [item])
  let deductible := divR .down (input * vat.proRataBp company.sales) BP
  [charge .vat vat.name (isum (company.sales.map (·.net))) id (fun _ => output - deductible)
    (event := "supplies") (bearer := .consumer) (statute := productStatute water press food restaurant transport ++ "; čl. 37–38, 42(3), 55, 56")]

def uncertainBasket (context : CanonGlobal) (good : Good) : Bool :=
  context.consumption.zipIdx.any fun (item, index) =>
    let record := itemRecord context.raw "consumption" index
    vatGroup item.good record == good && item.amount > 0 && (productVat context record item.good).isNone

def waterNotes (context : CanonGlobal) : List String :=
  (if uncertainBasket context .water then ["5111: water supply route not identified; basket VAT excludes that item (Pravilnik 117/24 čl. 8)"] else []) ++
  (if uncertainSettlement context .water then ["5111: water supply route not identified on a material sale or input; business net VAT not computed (Pravilnik 117/24 čl. 8)"] else []) ++
  (if uncertainBasket context .newspapers then ["5111: press classification or supply date unresolved; basket VAT excludes that item (Pravilnik 117/24 čl. 9, 16; 28/25 čl. 3)"] else []) ++
  (if uncertainSettlement context .newspapers then ["5111: press classification or supply date unresolved on a material sale or input; business net VAT not computed (Pravilnik 117/24 čl. 9, 16; 28/25 čl. 3)"] else []) ++
  (if uncertainBasket context .food then ["5111: food product not identified sufficiently for art. 2; basket VAT excludes that item (Pravilnik 117/24)"] else []) ++
  (if uncertainSettlement context .food then ["5111: food product not identified sufficiently for art. 2 on a material sale or input; business net VAT not computed (Pravilnik 117/24)"] else []) ++
  (if uncertainBasket context .restaurants then ["5111: restaurant supply or allocation unresolved; basket VAT excludes that item (ZPDV čl. 24a(2)(3))"] else []) ++
  (if uncertainSettlement context .restaurants then ["5111: restaurant supply or allocation unresolved on a material sale or deductible input; net business VAT not computed (ZPDV čl. 24a(2)(3))"] else []) ++
  (if uncertainBasket context .transport then ["5111: transport class or taxable domestic portion unresolved; basket VAT excludes that item (ZPDV čl. 24, 24a(1)(7))"] else []) ++
  (if uncertainSettlement context .transport then ["5111: transport class or taxable domestic portion unresolved on a material sale or input; net business VAT not computed (ZPDV čl. 24, 24a(1)(7))"] else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Porez na dodatu vrijednost", covers := [.vat],
     run := fun args g prev =>
       productBasket g ++ productBusiness g }]

def absent : List Absent :=
  []

def notes : List String := ["ME 5111: PwC, last reviewed 15 July 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the EU-style structure the source describes (health, education, finance, insurance, residential rent), not quoted item by item"] else [])
  ++ (if !g.consumption.isEmpty && !(basketMaterial g .food || basketMaterial g .water || basketMaterial g .newspapers || basketMaterial g .restaurants || basketMaterial g .transport) then ["the act's own text not reached: rates from PwC Worldwide Tax Summaries (reliable secondary host)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then ["excise (Zakon o akcizama (not read)) not modelled"] else [])
  ++ waterNotes g

#guard vat.embedded { good := .clothing, amount := 12100 } == 2100
#guard vat.embedded { good := .books, amount := 11500 } == 1500
#guard vat.embedded { good := .medicines, amount := 10700 } == 700
#guard vat.net { turnover := 30000, sales := [{ good := .other, net := 30000 }] } == 0

end MeGlobal.Consumption
