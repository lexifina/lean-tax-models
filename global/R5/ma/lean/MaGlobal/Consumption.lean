import MaGlobal.Sub
import TaxKernel.Global2
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import MaGlobal.FamilyIds

/-!
# Morocco 2025: TVA (5111); TIC on cigarettes (5121)

Source: Code général des impôts, DGI edition 2025 (with LF n° 60-24 for 2025; `world/B06-mena/ma/law/cgi2025fr.pdf`,
linked as `law/cgi2025fr.txt`):
* art. 99 (LF 55-23): "A.- 20 %"; "B.- 10 %" 1° with deduction: hotels and restaurants, cafés; refined petroleum oils
  ("les huiles de pétrole … brutes ou raffinées"); petroleum gas; banking and credit operations; water for public
  networks (applicable from 1 January 2024, art. 247-XXXXI-A).
* art. 247-XXXXI transitional rates for 2025: B electricity 18 % "à compter du 1er janvier 2025"; G urban transport
  and road transport of passengers 12 % "à compter du 1er janvier 2025".
* art. 91 exemptions without deduction used: I-A 1° bread, flour, 2° milk, 6° meat (the basket's `food` is taken as
  exempt and flagged); journals, publications and books; private education services.
* Taxes intérieures de consommation, Dahir portant loi 1-77-340 art. 9, tableau G (cigarettes) as scheduled by LF 76-21
  (2022) for its fourth year, 1 January 2025; restated in Annex V of the customs circular 6619/210 of 26/12/2024 on
  LF 60-24 (`law/adii_circ6619-210_20241226_lf2025.pdf`, douane.gov.ma copy archived 2024-12-27): "Cigarettes … 400
  dirhams les 1000 cigarettes | 61% [du prix de vente public hors TVA et TIC spécifique] | 900,9 dirhams les 1000
  cigarettes [minimum de perception]". With `P` the retail price net of TVA (20 %) and `q` sticks:
  TIC = max (0,4 q + 0,61 (P − 0,4 q), 0,9009 q) = max (0,156 q + 0,61 P, 0,9009 q): the kernel rule carries the
  identity (specific 156 per 1000 on top of 61 % of the price net of TVA; guard below checks it against the statute's
  form). Other TIC tables (beverages other than tableau L, alcohol, fuels) not read for 2025: not computed.
* **Tableau L (pass 3r)**, same circular, section VIII.2 and Annex V (pp. 42-43): LF 55-23 set a TIC on products
  containing added sugar in two yearly steps from 1/1/2024; the second step "à compter du 1er Janvier 2025" restates
  tableau L by "teneur en sucre ajouté en grammes (pour 100 g ou 100 ml)", quotité per 100 kg. Drinks modelled (line
  `sub` and `sugarMg100ml`; the unit is 100 kg, **one litre taken as one kg**, the density is not in the text): item 6
  "Boissons préparées à base d'eau contenant 10% ou plus de jus de fruits" plus de 7 g: **37,5 DH** (`sub`
  `"juiceDrinks"`); item 4 "Boissons au lait" plus de 8 g: **120 DH** (`"milkDrinks"`), "Lait aromatisé" plus de 8,5 g:
  **120 DH** (`"flavouredMilk"`); item 11 "Sirops" plus de 49 g: **450 DH** (`"syrups"`). "Plus de" = strictly more
  (bands from 7 001, 8 001, 8 501, 49 001 mg). Foods of tableau L (biscuits, confectionery, chocolate, dairy desserts,
  jam, cereals, ...) are not basket goods: not computed. Sodas without juice are not in tableau L (their own TIC not read).
-/

namespace MaGlobal
open TaxKernel TaxKernel.Global R5Common

def tva : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 2000, reduced := 1000, reduced2 := 1800, superReduced := 1200,
    classOf := fun g => match g with
      | .restaurants | .hotels | .petrol | .diesel | .heatingOil | .gas | .financial | .water => .reduced
      | .electricity => .reduced2
      | .transport => .superReduced
      | .food | .books | .newspapers | .education => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem tva_valid : TaxKernel.Global.Vat.wf tva = true := by decide

/-- Tableau G, cigarettes: `0,4 q + 0,61 (P − 0,4 q)` written as `0,156 q + 0,61 P` (`P` net of TVA), minimum 0,9009 q. -/
def ticCigarettes : ExciseRule :=
  { good := .cigarettes, name := "Taxe intérieure de consommation (tabacs manufacturés)", perUnitNum := 156, perUnitDen := 1000,
    adValoremBp := 6100, valueBase := .netOfVat, vatBp := 2000, minNum := 9009, minDen := 10000,
    statute := "Dahir 1-77-340 art. 9 tableau G (LF 76-21, 4th year, 1/1/2025): 400 DH/1000 + 61 % of the price net of TVA and specific TIC, minimum 900,9 DH/1000" }

/-- Tableau L (circular 6619/210 Annex V, 1/1/2025): DH per 100 kg read as per 100 l: `(from mg/100 ml, num, den)` per litre. -/
def ticSucre : List ExciseRule :=
  [ { good := .nonAlcoholic, sub := MaGlobal.MaSub.«juiceDrinks».text, name := "TIC produits contenant du sucre (boissons à base de jus)", sugarBands := [(7001, 3, 8)],
      statute := "Dahir 1-77-340 art. 9 tableau L (LF 55-23, 2nd step 1/1/2025; circular 6619/210 Annex V item 6): plus de 7 g/100 ml, 37,5 DH/100 kg" },
    { good := .nonAlcoholic, sub := MaGlobal.MaSub.«milkDrinks».text, name := "TIC produits contenant du sucre (boissons au lait)", sugarBands := [(8001, 6, 5)],
      statute := "Dahir 1-77-340 art. 9 tableau L (circular 6619/210 Annex V item 4): boissons au lait plus de 8 g/100 ml, 120 DH/100 kg" },
    { good := .nonAlcoholic, sub := MaGlobal.MaSub.«flavouredMilk».text, name := "TIC produits contenant du sucre (lait aromatisé)", sugarBands := [(8501, 6, 5)],
      statute := "Dahir 1-77-340 art. 9 tableau L (circular 6619/210 Annex V item 4): lait aromatisé plus de 8,5 g/100 ml, 120 DH/100 kg" },
    { good := .nonAlcoholic, sub := MaGlobal.MaSub.«syrups».text, name := "TIC produits contenant du sucre (sirops)", sugarBands := [(49001, 9, 2)],
      statute := "Dahir 1-77-340 art. 9 tableau L (circular 6619/210 Annex V item 11): sirops plus de 49 g/100 ml, 450 DH/100 kg" } ]

def ticSucreSubs : List String := ["juiceDrinks", "milkDrinks", "flavouredMilk", "syrups"]

/-- The statute's form, for the guard. -/
def ticStatute (netPrice q : Int) : Int := max (divR .down (400 * q) 1000 + divR .down (6100 * (netPrice - divR .down (400 * q) 1000)) BP) (divR .down (9009 * q) 10000)

/-- DGI CGI2025 articles91/92/99/247. Explicit eligibility and 2025 dates; inputs and registration crossings remain unpriced. -/
def maDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def maLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def maRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "maOrdinaryDomestic" => some 2000
  | .food, "maBreadArticle91" => some 0
  | .food, "maBiscuitOutsideExemptions" => some 2000
  | .food, "maMilkArticle91" => some 0
  | .food, "maRawSugar" => some 0
  | .food, "maRefinedSugarArticle247" => some 900
  | .food, "maMilledRice" => some 1000
  | .food, "maPasta" => some 1000
  | .food, "maShortUncookedUnfilledPastaArticle91" => some 1000
  | .food, "maOtherPastaArticle99" => some 1000
  | .food, "maEdibleFluidOilNotPalmNotArtisan" => some 1000
  | .food, "maPalmOilOutsideExemptions" => some 2000
  | .food, "maArtisanOliveOil" => some 0
  | .food, "maCookingSalt" => some 1000
  | .food, "maCannedSardines" => some 0
  | .food, "maFreshFrozenMeat" => some 0
  | .medicines, "maPharmaceuticalProduct" => some 0
  | .health, "maPhysicianService" => some 0
  | .health, "maDentalService" => some 0
  | .health, "maMedicalLaboratory" => some 0
  | .water, "maPublicDistributionDomesticUse" => some 0
  | .water, "maPublicDistributionOtherUse" => some 1000
  | .electricity, "maOrdinaryElectricity" => some 1800
  | .electricity, "maElectricityMeterRental" => some 1500
  | .electricity, "maRenewableProducerSale" => some 1000
  | .transport, "maDomesticUrbanRoadTransport" => some 1200
  | .transport, "maDomesticRailTransport" => some 1800
  | .recreation, "maMuseumCinemaTheatreTicket" => some 1000
  | .recreation, "maOrdinaryCommercialService" => some 2000
  | .insurance, "maInsurerArticle91ID3" => some 0
  | .financial, "maInsuranceBrokerCommission" => some 1000
  | .financial, "maOrdinaryBankCredit" => some 1000
  | .financial, "maStudentEducationLoanInterest" => some 0
  | .restaurants, "maSchoolCateringEnrolledStudents" => some 0
  | .restaurants, "maOrdinaryRestaurant" => some 1000
  | .hotels, "maOrdinaryHotel" => some 1000
  | .books, "maPrintedBook" => some 0
  | .newspapers, "maPrintedPeriodical" => some 0
  | _, _ => none

def maDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !maDate date || value < 0 then none else
  do
    let bp ← maRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def maScopedStatute : String := "Morocco CGI2025 arts91/92/99/247 XXXXI; qualified domestic categories, 2025 transitional rates; https://www.tax.gov.ma/wps/portal/DGI/Documentation-fiscale/Code-general-des-impots"

def maBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => MaGlobal.MaScope.ofText x.sub == .scoped

def maBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    maDue s.good line (maLineDate line g) s.amount true

def maBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && maDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (maBasketAmounts g).all (·.isSome)

def maBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !maBasketActive g then
    [tva.basketCharge g.consumption "CGI art. 99 A (20 %), B (10 %); art. 247-XXXXI B (18 %), G (12 %) for 2025; art. 91"]
  else if !maBasketReady g then [] else
    [charge .vat tva.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((maBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := maScopedStatute)]

def maVatRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def maBusinessActive (g : CanonGlobal) : Bool := (maVatRegime g).startsWith "ma"
def maBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    maDue s.good line (maLineDate line g) s.net false
def maBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && maDate (TaxKernel.K.«date».str g.raw)
  && maVatRegime g == "maRegistered2025" && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (maBusinessAmounts g).all (·.isSome)
def maBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !maBusinessActive g then [tva.businessCharge g.company "CGI art. 99, 101-104 (deduction, prorata)"] else
  if !maBusinessReady g then [] else
  [charge .vat tva.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((maBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := maScopedStatute)]

def consumption : Family :=
  { name := "5111 TVA, 5121 TIC", id := some MaGlobal.FamilyIds.fam5111Tva5121Tic, covers := [.vat, .excise],
    run := fun _ g _ =>
      maBasket g ++ maBusiness g
      ++ exciseRuleCharges [ticCigarettes] g
      ++ exciseRuleCharges ticSucre g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if (maBasketActive g && !maBasketReady g) || (maBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !maBusinessReady g) then
    ["5111 grade C: qualified2025 domestic registered status required; input credits, unknown classifications, exports and other dates unpriced"] else []) ++
  (if !maBasketActive g && g.consumption.any (·.good == .food) then ["TVA: food taken as exempt (bread, flour, milk, meat: art. 91); oils, rice, pasta are 10 %, processed foods 20 %"] else [])
  ++ (if !maBasketActive g && g.consumption.any (fun s => s.good == .medicines || s.good == .health) then ["TVA on medicines and health services (art. 91, 99) not read: taxed at 20 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .petrol || s.good == .diesel || s.good == .tobaccoOther) then
    ["taxes intérieures de consommation other than on cigarettes and tableau L drinks (Dahir 1-77-340 art. 9 tables for alcohol, fuels, other tobacco): 2025 quotités not read; not computed"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && !(ticSucreSubs.contains x.sub)) then
    ["TIC on non-alcoholic drinks: only tableau L drinks (sub juiceDrinks, milkDrinks, flavouredMilk, syrups) are computed; sodas and other drinks (their own TIC table not read) are not"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && ticSucreSubs.contains x.sub && (x.sugarMg100ml ≤ 0 || s.quantity ≤ 0)) then
    ["TIC tableau L: a drink line without sugarMg100ml or quantity (litres) is not taxed"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes && s.quantity <= 0) then
    ["TIC cigarettes: line without quantity (sticks): specific part and minimum not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tva.embedded { good := .clothing, amount := 12000 } == 2000
-- 2,000 cigarettes (quantity in thousandths: 2,000,000) sold 6,000 DH: net of TVA 5,000; statute 800 + 0,61 × 4,200
#guard ticCigarettes.dutyOn { good := .cigarettes, amount := 6000, quantity := 2000000 } {} == ticStatute 5000 2000
#guard ticStatute 5000 2000 == 3362
-- sold 2,000 DH: 312 + 1,016 < the minimum 0,9009 × 2,000 = 1,801
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ticCigarettes.dutyOn { good := .cigarettes, amount := 2000, quantity := 2000000 } {} == 1801
#guard tva.embedded { good := .restaurants, amount := 11000 } == 1000
#guard tva.embedded { good := .electricity, amount := 11800 } == 1800
#guard tva.embedded { good := .transport, amount := 11200 } == 1200

-- tableau L: 2 l of a juice drink with 9 g/100 ml: 2 x 0,375 = 0,75 -> 0 (down); 100 l: 37
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ticSucre.getD 0 default).dutyOn { good := .nonAlcoholic, amount := 1000, quantity := 100000 } { sub := "juiceDrinks", sugarMg100ml := 9000 } == 37
#guard (ticSucre.getD 0 default).dutyOn { good := .nonAlcoholic, amount := 1000, quantity := 100000 } { sub := "juiceDrinks", sugarMg100ml := 7000 } == 0
#guard (ticSucre.getD 3 default).dutyOn { good := .nonAlcoholic, amount := 1000, quantity := 10000 } { sub := "syrups", sugarMg100ml := 60000 } == 45

end MaGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (MaGlobal.maDate "2025-01-31") && !(MaGlobal.maDate "2025-01-32")
#guard (MaGlobal.maDate "2025-02-28") && !(MaGlobal.maDate "2025-02-29")
#guard (MaGlobal.maDate "2025-03-31") && !(MaGlobal.maDate "2025-03-32")
#guard (MaGlobal.maDate "2025-04-30") && !(MaGlobal.maDate "2025-04-31")
#guard (MaGlobal.maDate "2025-05-31") && !(MaGlobal.maDate "2025-05-32")
#guard (MaGlobal.maDate "2025-06-30") && !(MaGlobal.maDate "2025-06-31")
#guard (MaGlobal.maDate "2025-07-31") && !(MaGlobal.maDate "2025-07-32")
#guard (MaGlobal.maDate "2025-08-31") && !(MaGlobal.maDate "2025-08-32")
#guard (MaGlobal.maDate "2025-09-30") && !(MaGlobal.maDate "2025-09-31")
#guard (MaGlobal.maDate "2025-10-31") && !(MaGlobal.maDate "2025-10-32")
#guard (MaGlobal.maDate "2025-11-30") && !(MaGlobal.maDate "2025-11-31")
#guard (MaGlobal.maDate "2025-12-31") && !(MaGlobal.maDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(MaGlobal.maDate "2025-13-01") && !(MaGlobal.maDate "2025-01-00")
-- B1 helper tests: end
