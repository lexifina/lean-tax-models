import MeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# ME 2025: Porez na dodatu vrijednost (5111); excises not modelled in this pass

Source: PwC Worldwide Tax Summaries, Montenegro, Corporate - Other taxes, accessed 2025-07-18 (an archived copy; `me/law/pwc_other_wb2025.html`); sha256 in `law/SHA256SUMS`.
* VAT 21 %; 15 %: books, qualifying serial publications, some hospitality and accommodation; 7 %: bread, flour, milk and dairy, schoolbooks, medicines, orthopaedic / prosthetic devices, public transport
* registration: turnover > EUR 30 000 in the last 12 months (PwC page reviewed 15 July 2025)

Business registration in 2025 and 2026: Zakon o porezu na dodatu vrijednost čl. 42(3), 55, 56. Even below the small-supplier ceiling: ‘Poreski organ, na osnovu pismenog zahtjeva, donosi rješenje o upisu u registar za plaćanje PDV za period koji ne može biti kraći od tri godine.’ Effective status, not a pending application. Sources and dated amendments: global/owners/ME/VAT_REGISTRATION.md.
National water classification for 2025 and 2026: ZPDV čl. 24a(1)(5) ‘vode za piće, osim flaširane’; Pravilnik 117/24 čl. 8 ‘voda koja se isporučuje vodovodnom mrežom’, applied from 1 January 2025 (čl. 23). Both rates and scope: global/owners/ME/WATER_VAT.md.
National press VAT: ZPDV čl. 24a(1)(6) ‘dnevne i periodične štampe, osim štampe koja u cjelini ili većim dijelom uključuje reklamne sadržaje’ (7%); čl. 24a(2)(1) ‘knjiga, monografskih i serijskih publikacija’ (15%); otherwise čl. 24 ‘opštoj stopi od 21%’. Pravilnik 117/24 čl. 9 and 16; 28/25 čl. 3 expands print frequency from 27 March 2025. Both year keys: global/owners/ME/PRESS_VAT.md.
National retail food VAT, 2025 and 2026: ZPDV čl. 24a(1)(1) ‘po sniženoj stopi od 7% … osnovnih proizvoda za ljudsku ishranu’; Pravilnik 117/24 čl. 2, 23 defines bread and flour, specified milk products, labelled infant formula, edible fats/oils, meat, eggs and sugar. Other ordinary taxable retail supplies: ZPDV čl. 24 ‘po opštoj stopi od 21%’. See global/owners/ME/FOOD_VAT.md for scope and original provisions.
National domestic restaurant service, 2025 and 2026: ZPDV čl. 24a(2)(3) ‘po sniženoj stopi od 15% … usluga pripremanja i usluživanja hrane, pića i napitaka … u objektima za pružanje ugostiteljskih usluga’. The statutory exclusions take čl. 24 ‘po opštoj stopi od 21%’; Pravilnik 117/24 čl. 18 identifies alcoholic and sweetened/flavoured drinks. Input representation expenses: čl. 37(5)(2) ‘ne smije odbiti … izdataka za reprezentaciju’. See global/owners/ME/HOSPITALITY_VAT.md for versions, conditions and sources.
National transport VAT, 2025 and 2026: ZPDV čl. 24a(1)(7) ‘po sniženoj stopi od 7% … usluga javnog prevoza putnika i njihovog ličnog prtljaga’; Pravilnik 117/24 čl. 10. Ordinary domestic commercial road freight, not connected with imports, exports or an exemption: čl. 24 ‘po opštoj stopi od 21%’. Taxable domestic road passenger portion only (former čl. 17(4)(2); čl. 17b from 6 February 2026). See global/owners/ME/TRANSPORT_VAT.md.
National medicines VAT in 2025 and 2026: ZPDV čl. 24a(1)(2) ‘po sniženoj stopi od 7% … ljekova … osim ljekova iz člana 25 stav 1 tačka 9’; čl. 25(1)(9) ‘po stopi od 0 % … određena listom … koja se propisuju i izdaju na teret Republičkog fonda za zdravstveno osiguranje’. See global/owners/ME/MEDICINE_VAT.md.
Domestic textbooks and teaching supplies, 2025 and 2026: ZPDV čl. 24a(1)(4) ‘po sniženoj stopi od 7% … udžbenika i nastavnih sredstava’; other books under čl. 24a(2)(1) ‘po sniženoj stopi od 15% … knjiga, monografskih i serijskih publikacija’; otherwise čl. 24 ‘po opštoj stopi od 21%’. Pravilnik 117/24 čl. 6, 7, 16, 23; global/owners/ME/SCHOOL_SUPPLIES_VAT.md.
Ordinary domestic taxable retail supplies, both 2025 and 2026: ZPDV čl. 24, 71c; Sl. list CG 50/17 čl. 3, 5: ‘po opštoj stopi od 21% od 1. januara 2018. godine’. A generic product is not proof of a preferential classification; the ordinary-basket citation is conditional, not a claim about every product.
National VAT, 2025 and 2026: ZPDV čl. 24a(2)(2) ‘po sniženoj stopi od 15% … usluga smještaja u ugostiteljskim objektima za smještaj’; Pravilnik 117/24 čl. 17 ‘usluga prenoćišta … kategorisanim’. Separate ordinary commercial meeting space: čl. 24 ‘po opštoj stopi od 21%’. Buyer representation: čl. 37(5)(2) ‘ne smije odbiti … izdataka za reprezentaciju’. See global/owners/ME/LODGING_VAT.md.
National VAT 2025 and 2026: ZPDV čl. 38(3)–(5), (7), ‘procenat od godišnje (kalendarske) osnovice i zaokružuje kao cijeli broj naviše’. Final annual turnover method for eligible common inputs; disposals of own equipment and incidental financial/immovable transactions excluded, non-price-linked grants included in denominator if stated. Not a calculation of a provisional monthly percentage. See global/owners/ME/ANNUAL_VAT_SHARE.md.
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

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Zakon o porezu na dodatu vrijednost (21 %, 15 %, 7 %; registration above 30 000 EUR)"

def creditableSale (item : Supply) : Bool :=
  item.exported || vat.classOf item.good != .exempt

def annualVatShareBp (company : Company) (raw : Lean.Json) : Option Int := do
  let credit := isum ((company.sales.filter creditableSale).map (·.net))
  let noCredit := isum ((company.sales.filter (fun item => !creditableSale item)).map (·.net))
  let (excludedCredit, excludedNoCredit, grants) ← match (raw.getObjVal? TaxKernel.K.«meVatAnnualAdjustments».name).toOption with
    | none => some ((0 : Int), (0 : Int), (0 : Int))
    | some detail => do
      let fields ← detail.getObj?.toOption
      if fields.size != 3 then none else
      let amount := fun key => (detail.getObjVal? key).toOption.bind (fun value => value.getInt?.toOption)
      let excludedCredit ← amount "excludedCreditTurnover"
      let excludedNoCredit ← amount "excludedNoCreditTurnover"
      let grants ← amount "denominatorGrants"
      pure (excludedCredit, excludedNoCredit, grants)
  if excludedCredit < 0 || excludedNoCredit < 0 || grants < 0 || excludedCredit > credit || excludedNoCredit > noCredit then none else
  let numerator := credit - excludedCredit
  let denominator := numerator + noCredit - excludedNoCredit + grants
  if denominator ≤ 0 then none else return 100 * divR .up (100 * numerator) denominator

def waterClass (raw : Lean.Json) : Option RateClass :=
  match TaxKernel.K.«sub».str raw with
  | "mainsDrinkingWater" => some .reduced2
  | "bottled" | "bottledWater" => some .standard
  | _ => none

def pressClass (context : CanonGlobal) (raw : Lean.Json) : Option RateClass := do
  let lineDate := (context.raw.getObjVal? TaxKernel.K.«date».name).toOption
  let year := (lineDate.bind fun value => value.getStr?.toOption.bind dateYear?).getD context.year
  let date ← match (raw.getObjVal? TaxKernel.K.«date».name).toOption.orElse (fun _ => lineDate) with
    | none => some none
    | some (.str text) => if validDate text && dateYear? text == some year then some (dateKey? text) else none
    | _ => none
  let subtype ← match (raw.getObjVal? TaxKernel.K.«sub».name).toOption with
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
  match TaxKernel.K.«sub».str raw with
  | "ordinaryWheatBread" | "wheatFlour" | "ryeFlour" | "buckwheatFlour" | "pasteurisedCowMilk"
  | "plainCowYogurt" | "plainKefir" | "labelledInfantMilkFormula" | "lard" | "sunflowerOil" | "oliveOil"
  | "freshBeef" | "plainMincedBeef" | "freshFish" | "chilledFish" | "freshShellEggs" | "caneSugarCubes"
  | "crystalBeetSugar" => some .reduced2
  | "sweetenedYogurt" | "flavouredYogurt" | "marinatedBeef" | "tableSalt" | "freshEatingOranges"
  | "coffeeGreen" | "coffeeRoasted" | "coffeeExtract" => some .standard
  | _ => none

def listedSchoolSupply (raw : Lean.Json) : Bool :=
  match TaxKernel.K.«sub».str raw with
  | "schoolExerciseBook" | "plainGraphitePencil" | "writingChalk" | "drawingCompass" | "ruler" | "protractor" | "slideProjector" | "overheadProjector" | "plasticine" | "colouredPencils" | "waxCrayons" | "watercolours" | "temperaPaints" | "drawingSetSquare" | "drawingPad" => true
  | _ => false

def bookClass (good : Good) (raw : Lean.Json) : Option RateClass :=
  if good == .other then (if listedSchoolSupply raw then some .reduced2 else none) else
  match (raw.getObjVal? TaxKernel.K.«sub».name).toOption with
  | none => some .reduced
  | some (.str subtype) => match subtype with
    | "documentedCurriculumTextbook" | "documentedHigherEducationTextbook" | "documentedSchoolWorkbook" => some .reduced2
    | "" | "cipIsbnMonograph" => some .reduced
    | "nonTeachingNonSerialBookNoCip" => some .standard
    | _ => none
  | _ => none

def vatGroup (good : Good) (raw : Lean.Json) : Good :=
  if good == .other && TaxKernel.K.«good».str raw == "other" && listedSchoolSupply raw then .books else
  if good != .nonAlcoholic then good else
  match TaxKernel.K.«sub».str raw with
  | "milk" | "yogurt" | "kefir" | "pasteurisedCowMilk" | "plainCowYogurt" | "plainKefir"
  | "labelledInfantMilkFormula" | "sweetenedYogurt" | "flavouredYogurt" => .food
  | _ => good

def restaurantClass (raw : Lean.Json) : Option RateClass :=
  match (raw.getObjVal? TaxKernel.K.«sub».name).toOption with
  | none => some .reduced
  | some (.str subtype) => match subtype with
    | "" | "onPremisesPreparedMeal" | "servedPlainWater" | "servedPlainSparklingWater" => some .reduced
    | "servedBeer" | "servedWine" | "servedFermentedAlcohol" | "servedIntermediateAlcohol" | "servedSpirits" | "servedSweetenedCola" | "servedSweetenedStillDrink" | "servedFlavouredWater" | "servedDietCola" | "servedCoffee" => some .standard
    | _ => none
  | _ => none

def representationInput (record : Lean.Json) : Bool := TaxKernel.K.«meRepresentationExpense».bool record

def lodgingClass (record : Lean.Json) : Option RateClass := do
  match (record.getObjVal? TaxKernel.K.«situs».name).toOption with
  | some (.str "ME") => pure ()
  | none => if TaxKernel.K.«export».bool record then none else pure ()
  | _ => none
  match (record.getObjVal? TaxKernel.K.«sub».name).toOption with
  | none | some (.str "") | some (.str "ordinaryRoom") | some (.str "categorisedOvernightStay") => return .reduced
  | some (.str "standaloneCommercialMeetingRoom") => return .standard
  | _ => none

def transportClass (record : Lean.Json) : Option RateClass :=
  match (record.getObjVal? TaxKernel.K.«sub».name).toOption with
  | none => some .reduced2
  | some (.str subtype) => match subtype with
    | "" | "domesticUrbanBusFare" | "domesticSuburbanFare" | "domesticIntercityFare" | "domesticLicensedTaxiFare" | "accompaniedPersonalBaggageFare" | "allocatedDomesticPublicRoadLeg" => some .reduced2
    | "domesticOrdinaryRoadFreight" | "domesticHouseholdRemovals" => some .standard
    | _ => none
  | _ => none

def medicineClass (record : Lean.Json) : Option RateClass :=
  match (record.getObjVal? TaxKernel.K.«meMedicineFundStatus».name).toOption with
  | none | some (.str "outsideFundList") => some .reduced2
  | some (.str "fundListedAndDispensed") => some .zero
  | _ => none

def productVat (context : CanonGlobal) (raw : Lean.Json) (good : Good) : Option Vat := do
  let rateClass ← match vatGroup good raw with
    | .books => bookClass good raw
    | .medicines => medicineClass raw
    | .transport => transportClass raw
    | .restaurants => restaurantClass raw
    | .hotels => lodgingClass raw
    | .food => foodClass raw
    | .water => waterClass raw
    | .newspapers => pressClass context raw
    | _ => some (vat.classOf good)
  return { vat with classOf := fun _ => rateClass }

def itemRecord (raw : Lean.Json) (key : String) (index : Nat) : Lean.Json :=
  ((arrField raw key)[index]?).getD Lean.Json.null

def waterStatute : String := "Zakon o porezu na dodatu vrijednost čl. 24, 24a(1)(5), (3), Pravilnik 117/24 čl. 8: drinking water supplied through the water network; ordinary bottled water at the standard rate"

def productStatute (water press food restaurant transport medicine books lodging : Bool) : String :=
  let provision := "Zakon o porezu na dodatu vrijednost čl. 24, 24a(1)(6), (2)(1); Pravilnik 117/24 čl. 9, 16, 23; 28/25 čl. 3: press and serial publications"
  let provisions := (if water then [waterStatute] else []) ++ (if press then [provision] else []) ++
    (if food then ["Zakon o porezu na dodatu vrijednost čl. 24, 24a(1)(1); Pravilnik 117/24 čl. 2, 23: basic foods for human consumption"] else [])
  let provisions := if restaurant then provisions ++ ["Zakon o porezu na dodatu vrijednost čl. 24, 24a(2)(3); Pravilnik 117/24 čl. 18: preparation and service on hospitality premises"] else provisions
  let provisions := if transport then provisions ++ ["ZPDV čl. 24, 24a(1)(7); Pravilnik 117/24 čl. 10: public passenger fares and personal luggage, distinct from ordinary domestic freight"] else provisions
  let provisions := if medicine then provisions ++ ["ZPDV čl. 24a(1)(2), 25(1)(9): ordinary medicines and listed medicines prescribed and dispensed at Fund expense"] else provisions
  let provisions := if books then provisions ++ ["ZPDV čl. 24, 24a(1)(4), (2)(1); Pravilnik 117/24 čl. 6, 7, 16: textbooks, teaching supplies and other books"] else provisions
  let provisions := if lodging then provisions ++ ["ZPDV čl. 17(4)(1) / 17a, 24, 24a(2)(2); Pravilnik 117/24 čl. 17: domestic overnight accommodation at categorised establishments"] else provisions
  String.intercalate "; " provisions

def basketMaterial (context : CanonGlobal) (good : Good) : Bool :=
  context.consumption.zipIdx.any fun (item, index) => item.amount > 0 && vatGroup item.good (itemRecord context.raw "consumption" index) == good

def ordinaryRetailBasket (context : CanonGlobal) : Bool :=
  context.entity == .household && context.consumption.any (fun item => item.amount > 0) &&
  context.consumption.zipIdx.all fun (item, index) =>
    let record := itemRecord context.raw "consumption" index
    let category := TaxKernel.K.«good».str record
    (category == "clothing" || category == "other") && item.amount >= 0 &&
      record == Lean.Json.mkObj [("good", Lean.toJson category), ("amount", Lean.toJson item.amount)]

def ordinaryRetailStatute : String := "ZPDV čl. 24, 71c; Sl. list CG 50/17 čl. 3, 5: ordinary domestic taxable retail supplies at 21%, unless a preferential rate or exemption applies"

def productBasket (context : CanonGlobal) : List Charge :=
  let basket := context.consumption
  let press := basketMaterial context .newspapers
  let water := basketMaterial context .water
  let food := basketMaterial context .food
  let restaurant := basketMaterial context .restaurants
  let transport := basketMaterial context .transport
  let medicine := basketMaterial context .medicines
  let books := basketMaterial context .books
  let lodging := basketMaterial context .hotels
  if basket.isEmpty then [] else
  if !(water || press || food || restaurant || transport || medicine || books || lodging) then [vat.basketCharge basket (if ordinaryRetailBasket context then ordinaryRetailStatute else vatStatute)] else
  let known := basket.zipIdx.filterMap fun (item, index) => do
    if (press || food || restaurant || transport || medicine || books || lodging) && item.amount == 0 then none else
    let schedule ← productVat context (itemRecord context.raw "consumption" index) item.good
    return (item.amount, schedule.embedded item)
  if known.isEmpty then [] else
  [charge .vat vat.name (isum (known.map Prod.fst)) id (fun _ => isum (known.map Prod.snd))
    (eventTag := some .basket) (bearer := .consumer) (statute := productStatute water press food restaurant transport medicine books lodging)]

def materialSupply (good : Good) (item : Supply) (record : Lean.Json) (sale : Bool) : Bool :=
  vatGroup item.good record == good && item.net != 0 && !(sale && item.exported && item.good != .hotels)

def uncertainSettlement (context : CanonGlobal) (good : Good) : Bool :=
  let company := context.company
  let raw := context.raw.getObjValD TaxKernel.K.«company».name
  let unknown := fun (key : String) (items : List Supply) (sale : Bool) => items.zipIdx.any fun (item, index) =>
    let record := itemRecord raw key index
    materialSupply good item record sale && (sale || !representationInput record) && (productVat context record item.good).isNone
  context.entity == .company && !company.sales.isEmpty && (company.turnover > vat.threshold || TaxKernel.K.«vatRegistered».bool raw) &&
    (unknown "sales" company.sales true || unknown "inputs" company.inputs false)

def inputBeforeShare (context : CanonGlobal) : Int :=
  let raw := context.raw.getObjValD TaxKernel.K.«company».name
  isum (context.company.inputs.zipIdx.map fun (item, index) =>
    let record := itemRecord raw "inputs" index
    if representationInput record then 0 else ((productVat context record item.good).getD vat).inputTax [item])

def unresolvedAnnualShare (context : CanonGlobal) : Bool :=
  let company := context.company
  let raw := context.raw.getObjValD TaxKernel.K.«company».name
  context.entity == .company && !company.sales.isEmpty && (company.turnover > vat.threshold || TaxKernel.K.«vatRegistered».bool raw) &&
    (annualVatShareBp company raw).isNone && inputBeforeShare context != 0

def productBusiness (context : CanonGlobal) : List Charge :=
  let company := context.company
  if context.entity != .company || company.sales.isEmpty then [] else
  let raw := context.raw.getObjValD TaxKernel.K.«company».name
  let registered := TaxKernel.K.«vatRegistered».bool raw
  let present := fun (good : Good) (key : String) (items : List Supply) (sale : Bool) =>
    items.zipIdx.any fun (item, index) => materialSupply good item (itemRecord raw key index) sale
  let material := fun good => present good "sales" company.sales true || present good "inputs" company.inputs false
  let water := material .water
  let press := material .newspapers
  let food := material .food
  let restaurant := material .restaurants
  let transport := material .transport
  let medicine := material .medicines
  let books := material .books
  let lodging := material .hotels
  let represented := company.inputs.zipIdx.any fun (item, index) => item.net != 0 && representationInput (itemRecord raw "inputs" index)
  if company.turnover ≤ vat.threshold && !registered then [vat.businessCharge company vatStatute] else
  if uncertainSettlement context .water || uncertainSettlement context .newspapers || uncertainSettlement context .food || uncertainSettlement context .restaurants || uncertainSettlement context .transport || uncertainSettlement context .medicines || uncertainSettlement context .books || uncertainSettlement context .hotels then [] else
  let output := isum (company.sales.zipIdx.map fun (item, index) =>
    let sale := if item.good == .hotels then { item with exported := false } else item
    ((productVat context (itemRecord raw "sales" index) item.good).getD vat).outputTax [sale])
  let input := inputBeforeShare context
  let share := annualVatShareBp company raw
  if input != 0 && share.isNone then [] else
  let deductible := divR .down (input * share.getD 0) BP
  let basis := if represented || water || press || food || restaurant || transport || medicine || books || lodging then
      String.intercalate "; " (([productStatute water press food restaurant transport medicine books lodging].filter (· != "")) ++ (if represented then ["ZPDV čl. 37(5)(2): no input credit for representation expenditure"] else []) ++ ["čl. 37–38, 42(3), 55, 56"])
    else if registered && company.turnover ≤ vat.threshold then "Zakon o porezu na dodatu vrijednost čl. 24, 24a, 37–38, 42(3), 55, 56: effective VAT registration for the supplies"
    else vatStatute
  let mixed := company.sales.any (fun item => item.net != 0 && creditableSale item) && company.sales.any (fun item => item.net != 0 && !creditableSale item)
  let adjusted := (raw.getObjVal? TaxKernel.K.«meVatAnnualAdjustments».name).isOk
  let cite := if input != 0 && (mixed || adjusted) then basis ++ "; ZPDV čl. 38(3)–(5), (7): annual deductible turnover share rounded upward to a whole percent" else basis
  [charge .vat vat.name (isum (company.sales.map (·.net))) id (fun _ => output - deductible)
    (eventTag := some .supplies) (bearer := .consumer) (statute := cite)]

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
  (if uncertainSettlement context .transport then ["5111: transport class or taxable domestic portion unresolved on a material sale or input; net business VAT not computed (ZPDV čl. 24, 24a(1)(7))"] else []) ++
  (if uncertainBasket context .medicines then ["5111: medicine Fund status unresolved; basket excludes that item (ZPDV čl. 24a(1)(2), 25(1)(9))"] else []) ++
  (if uncertainSettlement context .medicines then ["5111: medicine Fund status unresolved on a material sale or input; net business VAT not computed (ZPDV čl. 24a(1)(2), 25(1)(9))"] else []) ++
  (if uncertainBasket context .books then ["5111: book or teaching-aid classification unresolved; basket omits that item (Pravilnik 117/24 čl. 6, 7, 16)"] else []) ++
  (if uncertainSettlement context .books then ["5111: book or teaching-aid classification unresolved on a material sale or input; net business VAT not computed (Pravilnik 117/24 čl. 6, 7, 16)"] else []) ++
  (if uncertainBasket context .hotels then ["5111: accommodation class, domestic location or package allocation unresolved; basket excludes that item (Pravilnik 117/24 čl. 17)"] else []) ++
  (if uncertainSettlement context .hotels then ["5111: accommodation class, domestic location or package allocation unresolved on a material sale or deductible input; net business VAT not computed (Pravilnik 117/24 čl. 17)"] else []) ++
  (if unresolvedAnnualShare context then ["5111: annual deduction basis unavailable or inconsistent; business VAT with material input credit not computed (ZPDV čl. 38)"] else [])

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
  ++ (if !ordinaryRetailBasket g && !g.consumption.isEmpty && !(basketMaterial g .food || basketMaterial g .water || basketMaterial g .newspapers || basketMaterial g .restaurants || basketMaterial g .transport || basketMaterial g .medicines || basketMaterial g .books || basketMaterial g .hotels) then ["the act's own text not reached: rates from PwC Worldwide Tax Summaries (reliable secondary host)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then ["excise (Zakon o akcizama (not read)) not modelled in this pass"] else [])
  ++ waterNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12100 } == 2100
#guard vat.embedded { good := .books, amount := 11500 } == 1500
#guard vat.embedded { good := .medicines, amount := 10700 } == 700
#guard vat.net { turnover := 30000, sales := [{ good := .other, net := 30000 }] } == 0

end MeGlobal.Consumption
