import DzGlobal.Sub
import TaxKernel.Global2
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Algeria 2025: taxe sur la valeur ajoutée (5111)

Code des taxes sur le chiffre d'affaires (قانون الرسوم على رقم الأعمال), DGI 2025 Arabic edition (mfdgi.gov.dz dropfiles
category 776, file 2521, an archived copy 2025-02-22; saved `law/dgi_ctca_2025_ar.pdf`). The text layer's digits are font-shifted,
so the rates and item numbers were read on the page images (pp. 7-9, 13-16). Footnotes give each article's amending
finance laws (art. 21 last LF 2017 art. 26; art. 23 last LF 2024 art. 35; art. 9 last LF 2024 art. 34):
* art. 21: "يحصل الرسم على القيمة المضافة بالمعدل العادي 19%".
* art. 23: reduced rate 9 % on (1) the listed goods (live animals, fresh vegetables, pulses, cereals, rice, pasta,
  couscous, olive oil, durum flour products, pharmaceutical materials of ch. 30 fixed by regulation, books and printed
  matter 49.01, newspaper paper ...), (2) "عمليات البيع المتعلقة بتوزيع الكهرباء والغاز الطبيعي فيما يخص استهلاكا يقل
  عن 250 كيلواط/ساعي بالنسبة للكهرباء و 2500 وحدة حرارية لكل ثلاثة أشهر بالنسبة للغاز الطبيعي", (4) newspapers and
  periodicals, (8) social-housing rents, (9) medical professions, (16) shows, (17) heavy fuel oil, butane, propane and
  LPG fuel, (19) education services of State-approved establishments, (21) rail passenger transport, (27) digital
  books, (33) supply of drinking water to households.
* art. 9 exemptions: (1) cereals for flour, ordinary and superior flour, semolina, bread; (2) milk, cream, infant milk;
  (3) pharmaceutical products in the national nomenclature of medicines; (15) personal insurance contracts; (16) bank
  loans to households for a dwelling; (19)-(20) reinsurance, natural-catastrophe insurance.
Basket classes: medicines exempt (9-3); insurance exempt (9-15, personal insurance); food 9 % (art. 23 list; bread,
flour, milk exempt and other foods 19 %: flagged); water, gas, heating oil, health, education, books, newspapers 9 %;
electricity 9 % on the first 1,000 kWh a year (250 kWh a quarter, an even consumption assumed) and 19 % beyond when a
quantity is given; rent outside VAT (flagged: a private dwelling let is not taken as a taxable operation; social-housing
rents 9 %); every other good 19 % (incl. petrol, diesel, transport other than rail, banking, communication).
**Grade A** (official 2025 code edition read on the page images).
-/

namespace DzGlobal
open TaxKernel TaxKernel.Global R5Common

def tva : Vat :=
  { name := "الرسم على القيمة المضافة", standard := 1900, reduced := 900,
    classOf := fun g => match g with
      | .medicines | .insurance | .rent => .exempt
      | .food | .water | .gas | .heatingOil | .health | .education | .books | .newspapers | .electricity => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem tva_valid : TaxKernel.Global.Vat.wf tva = true := by decide

/-- 250 kWh a quarter = 1,000 kWh a year, in thousandths of a kWh (`Spend.quantity`). -/
def elecCap : Int := 1000 * 1000

/-- Split an electricity spend: when quantity is absent (0), the CTCA art. 23-2 condition "less than 250 kWh/quarter"
cannot be established; the spend is treated as `.other` (19 %, art. 21) until the kWh are given.
When quantity exceeds the yearly 1,000 kWh cap, the low portion (9 %) is split from the high (19 %).
Every other spend and every electricity spend at or below the cap with a known quantity passes through unchanged. -/
def splitElec (s : Spend) : List Spend :=
  if s.good == .electricity && s.quantity == 0 then
    [{ s with good := .other }]  -- kWh absent: condition "< 250 kWh/quarter" unverifiable; standard 19 % (art. 21)
  else if s.good == .electricity && s.quantity > elecCap then
    let low := divR .down (s.amount * elecCap) s.quantity
    [{ s with amount := low, quantity := elecCap }, { good := .other, amount := s.amount - low }]
  else [s]

def basket (xs : List Spend) : List Spend := xs.flatMap splitElec

/-- DGI official CTCA2025, articles25 and28bis to28bis5, pages17/21.
https://www.mfdgi.gov.dz/ (official2025 Arabic CTCA, file2521, held law/dgi_ctca_2025_ar.pdf).
Rates read on page images: the PDF text layer has incorrect digit encodings.
Quantity is millilitres; ordinary petrol means regular/unleaded, with premium explicit.
The exportFuel subtype declares the article28bis5 export destination. -/
def excise2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then [] else
  (consumptionX g).filterMap fun (s,x) =>
    if s.quantity <= 0 then none else
    let rate : Option Int :=
      if s.good == .beer && s.abvBp > 0 && s.abvBp <= 10000 then
        some (if s.abvBp <= 500 then 4368 else 5560)
      else if s.good == .petrol && ([DzGlobal.DzSub.unstated, DzGlobal.DzSub.«standard», DzGlobal.DzSub.«regular», DzGlobal.DzSub.«unleaded», DzGlobal.DzSub.«premium», DzGlobal.DzSub.«exportFuel»].contains (DzGlobal.DzSub.ofText x.sub)) then
        some (if DzGlobal.DzSub.ofText x.sub == DzGlobal.DzSub.«exportFuel» then 0 else if DzGlobal.DzSub.ofText x.sub == DzGlobal.DzSub.«premium» then 1600 else 1700)
      else if s.good == .diesel && ([DzGlobal.DzSub.unstated, DzGlobal.DzSub.«standard», DzGlobal.DzSub.«exportFuel»].contains (DzGlobal.DzSub.ofText x.sub)) then
        some (if DzGlobal.DzSub.ofText x.sub == DzGlobal.DzSub.«exportFuel» then 0 else 900)
      else none
    rate.map fun n =>
      charge .excise (if s.good == .beer then "Taxe interieure de consommation" else "Taxe sur les produits petroliers")
        s.quantity id (fun q => divR .down (q * n) 100000)
        (event := "release for consumption") (bearer := .consumer)
        (statute := "CTCA2025 art25:beer<=5%4368DZD/hl,above5%5560;art28bis:regular/unleadedpetrol1700,premium1600,diesel900DZD/hl;art28bis5:exportfuel exemption; DGI2025pp17/21 https://www.mfdgi.gov.dz/")

/-- DGIofficial2025CTCA9/21/23,pageimages7-9,13-16 read. Explicitqualified
ordinarydomestic supplies outside Article8IFU/group exclusions/specialregimes;
noinputs/exports. Dates limited to1Jan-22Feb2025heldarchive. Article9qualified
exemptions and23listedgoods/services are facts, not inferred from broadGood.
Electricity/gas quarterlyrules, digitalpublicationproduction distinction,IFU
eligibility andlater2025 amendments remain outside this qualified path. -/
def dzDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
    && (month < 2 || (month == 2 && day <= 22))
  | _ => false

def dzLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def dzRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "dzOrdinaryDomestic" => some 1900
  | .food, "dzArticle9Bread" => some 0
  | .food, "dzArticle9FlourSemolina" => some 0
  | .food, "dzArticle9MilkCream" => some 0
  | .food, "dzFreshPotatoes0701" => some 900
  | .food, "dzPasta1902111000" => some 900
  | .food, "dzOrdinaryFoodOutsideExemptReducedLists" => some 1900
  | .medicines, "dzNationalMedicineNomenclature" => some 0
  | .insurance, "dzPersonalInsurance" => some 0
  | .insurance, "dzReinsurance" => some 0
  | .insurance, "dzNaturalCatastropheInsurance" => some 0
  | .insurance, "dzOrdinaryPropertyInsurance" => some 1900
  | .financial, "dzBankHouseholdHousingLoan" => some 0
  | .financial, "dzOrdinaryTaxableFinancialService" => some 1900
  | .rent, "dzManagedSocialHousingRent" => some 900
  | .rent, "dzOrdinaryTaxableCommercialRent" => some 1900
  | .transport, "dzRailPassenger" => some 900
  | .transport, "dzOrdinaryTaxableRoadPassenger" => some 1900
  | .education, "dzStateApprovedEstablishment" => some 900
  | .education, "dzOrdinaryUnapprovedTraining" => some 1900
  | .water, "dzDrinkingWaterHousehold" => some 900
  | .water, "dzOrdinaryNonHouseholdWater" => some 1900
  | .health, "dzMedicalProfession" => some 900
  | .books, "dzPrintedBook4901" => some 900
  | .newspapers, "dzPrintedPeriodicalArticle234" => some 900
  | _, _ => none

def dzDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !dzDate date || value < 0 then none else
  do
    let bp ← dzRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def dzScopedStatute : String := "AlgeriaCTCA2025art9exemptions,21standard19%,23reduced9%qualifiedsupplies;DGIofficial2025pp7-9,13-16images,held22Feb2025; https://www.mfdgi.gov.dz/"

def dzBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => DzGlobal.DzScope.ofText x.sub == .scoped

def dzBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    dzDue s.good line (dzLineDate line g) s.amount true

def dzBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && dzDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (dzBasketAmounts g).all (·.isSome)

def dzBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !dzBasketActive g then
    [tva.basketCharge (basket g.consumption) "CTCA art. 21 (19 %), 23 (9 %: list, electricity to 250 kWh/quarter), 9 (exemptions); DGI edition 2025"]
  else if !dzBasketReady g then [] else
    [charge .vat tva.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((dzBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := dzScopedStatute)]

def dzRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def dzBusinessActive (g : CanonGlobal) : Bool := (dzRegime g).startsWith "dz"

def dzBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    dzDue s.good line (dzLineDate line g) s.net false

def dzBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && dzDate (TaxKernel.K.«date».str g.raw)
  && dzRegime g == "dzOrdinary2025"
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (dzBusinessAmounts g).all (·.isSome)

def dzBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !dzBusinessActive g then [tva.businessCharge g.company "CTCA art. 21 (19 %); deduction art. 29 ff."] else
  if !dzBusinessReady g then [] else
  [charge .vat tva.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((dzBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := dzScopedStatute)]

def consumption : Family :=
  { name := "5111 الرسم على القيمة المضافة", covers := [.vat,.excise],
    run := fun _ g _ =>
      dzBasket g
      ++ dzBusiness g
      ++ excise2025 g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if (dzBasketActive g && !dzBasketReady g) || (dzBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !dzBusinessReady g) then
    ["5111 grade C: qualifiedordinarydomestic supplies within1January-22February2025archive required; laterdates,inputcredits,exports,IFU/groupstatus andelectricity/gasallocation requireadditionalfacts"] else []) ++
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .beer) then
    ["5121: dated2025 headline CTCA rates; genericpetrol meansregular/unleaded, premium andexportFuel explicit; beer needsstrength; otherfuel classes andbeerexportreliefs unpriced"] else []) ++
  (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["5121 grade C: CTCA25 tobacco requires net tobacco mass, product class and pretax statutory value; genericstickcount andretailpayment insufficient"] else []) ++
  (if !dzBasketActive g && g.consumption.any (·.good == .food) then
    ["TVA: food taken at 9 % (art. 23 list); bread, flour, semolina and milk are exempt (art. 9), foods outside the list 19 %"] else [])
  ++ (if !dzBasketActive g && g.consumption.any (fun s => s.good == .electricity && s.quantity == 0) then
    ["TVA on electricity: no kWh given; condition \"< 250 kWh/quarter\" (CTCA art. 23-2) unverifiable; standard 19 % applied (CTCA art. 21); supply the quantity in thousandths of a kWh to unlock the 9 % reduced rate"] else [])
  ++ (if !dzBasketActive g && g.consumption.any (·.good == .gas) then
    ["TVA on gas: taken at 9 % (art. 23-2 natural gas to 2,500 thermies a quarter, 23-17 butane/propane); natural gas above that is 19 %"] else [])
  ++ (if !dzBasketActive g && g.consumption.any (·.good == .rent) then
    ["TVA on rent: a private dwelling let taken as outside VAT; social-housing rents are 9 % (art. 23-8)"] else [])
  ++ (if !dzBasketActive g && g.consumption.any (·.good == .transport) then
    ["TVA on transport taken at 19 %; rail passenger transport is 9 % (art. 23-21)"] else [])
  ++ (if !dzBasketActive g && g.consumption.any (·.good == .insurance) then
    ["TVA: insurance taken as exempt personal insurance (art. 9-15); other insurance is taxable"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tva.embedded { good := .clothing, amount := 11900 } == 1900
#guard tva.embedded { good := .food, amount := 10900 } == 900
#guard tva.embedded { good := .medicines, amount := 5000 } == 0
-- 2,000 kWh for 2,000: half (1,000 kWh) at 9 %, the other half at 19 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tva.basket (basket [{ good := .electricity, amount := 2000, quantity := 2000000 }]) == 82 + 159
#guard tva.basket (basket [{ good := .electricity, amount := 1090, quantity := 1000000 }]) == 90

end DzGlobal
