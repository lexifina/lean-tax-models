import FmGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Micronesia: historical inactive state functions and current national import duties (2025/2026)

The opening historical research and functions through familiesPre11 are inactive. Current rules begin below
at National import duties. This is a custom country-written family (mkcons.py documents custom families as hand-written).

No VAT: the FSM has no national tax on general sales; the states levy sales taxes on the first commercial sale of
goods. Historical pre-audit research treated Pohnpei (the capital Palikir) as modelled; Chuuk, Kosrae and Yap have their own codes (not modelled).

**Pohnpei sales tax.** Code of the State of Pohnpei, 2012 edition (advance copy, fsmlaw.org
`pohnpei/code/pdf/pohnpei state 2012 code.pdf`; `fm/law/fm_pohnpei_code2012_t12ch2.txt`, sha256 in `SHA256SUMS`),
Title 12 ch. 2 (S.L. No. 4L-35-97 as amended):
* **12 PC 2-102**: "levied on the first commercial sale in Pohnpei State a sale tax … on the sale price": (1) tobacco
  and alcohol products 25 %; (2) fuels (gasoline, diesel, kerosene, LP gas) 2 %; (3) motor vehicles 7 %; (4) food and
  foodstuffs (incl. non-alcoholic beverages, 2-101 (2)) 2 %; (5) all other merchandise 5 %.
* **2-101 (4)**: sale price "exclusive of taxes applicable under this title". Services are not "merchandise"
  (2-101 (3)): not taxed. In the basket the tax is taken inside the household's price (rate / (1 + rate)); the first
  commercial sale is usually the importer's or wholesaler's, so this overstates the tax in a retail price.

**National import duties.** FSM Code (2014 edition, fsmlaw.org `fsm/code/title54/T54_Ch02.htm`;
`fm/law/fm_code2014_t54ch2.txt`), Title 54 **§ 221** (PL 9-139 § 9): cigarettes 25 % ad valorem; other tobacco 50 %;
soft drinks and non-alcoholic beverages 25 %; beer 25 %; distilled spirits $10 per gallon; wine 25 %; foodstuffs 3 %
(fresh citrus 25 %); gasoline and diesel 5 cents per gallon; all other imports 4 %. Booked as 5120 (customs duties,
OECD 5123) on the goods taken as imported: the ad valorem duties on the value before both taxes
(price / ((1 + duty) (1 + sales tax))), the specific ones per litre (1 gallon = 3.785411784 l). The general 3 % and 4 %
duties on all other imports are not modelled.
-/

namespace FmGlobal.Consumption
open TaxKernel TaxKernel.Global

/-- Pohnpei sales tax rate by good, bp (12 PC 2-102). -/
def pnBp (g : Good) : Int :=
  match g with
  | .beer | .wine | .spirits | .cigarettes | .tobaccoOther => 2500
  | .petrol | .diesel | .heatingOil | .gas => 200
  | .food | .nonAlcoholic => 200
  | .clothing | .medicines | .books | .newspapers | .recreation | .other => 500
  | _ => 0

/-- National import duty, ad valorem part, bp (FSMC 54 § 221). -/
def dutyBp (g : Good) : Int :=
  match g with
  | .cigarettes | .beer | .wine | .nonAlcoholic => 2500
  | .tobaccoOther => 5000
  | _ => 0

/-- Specific import duty per litre as a fraction (num, den): spirits $10 per gallon, fuels 5 cents per gallon. -/
def dutySpecific (g : Good) : Int × Int :=
  match g with
  | .spirits => (10000000, 3785412)
  | .petrol | .diesel => (50000, 3785412)
  | _ => (0, 1)

def salesTaxIn (s : Spend) : Int := divR .down (pos s.amount * pnBp s.good) (BP + pnBp s.good)

def dutyIn (s : Spend) : Int :=
  let (n, d) := dutySpecific s.good
  let spec := divR .down (s.quantity * n) (d * 1000)
  let netSt := divR .down (pos s.amount * BP) (BP + pnBp s.good)
  let adv := divR .down (netSt * dutyBp s.good) (BP + dutyBp s.good)
  spec + adv

def basketCharges (xs : List Spend) : List Charge :=
  ((xs.filter fun s => pnBp s.good > 0).map fun s =>
    charge .salesTax "Pohnpei State sales tax" s.amount id (fun _ => salesTaxIn s) (event := s.good.name)
      (level := .state) (bearer := .consumer)
      (statute := s!"Pohnpei Code 2012, 12 PC 2-102 ({pnBp s.good / 100} % of the sale price)"))
  ++ ((xs.filter fun s => dutyBp s.good > 0 || (dutySpecific s.good).1 > 0).map fun s =>
    charge .goodsOther "FSM import duty" s.amount id (fun _ => dutyIn s) (event := s.good.name) (bearer := .consumer)
      (statute := "FSM Code (2014) Title 54 § 221 (1)-(2), (4)-(7), (9)"))

def businessCharges (g : CanonGlobal) : List Charge :=
  let sales := g.company.sales.filter fun s => !s.exported && pnBp s.good > 0
  if g.entity == .company && !sales.isEmpty then
    [charge .salesTax "Pohnpei State sales tax" (isum (sales.map (·.net))) id
      (fun _ => isum (sales.map fun s => divR .down (pos s.net * pnBp s.good) BP)) (eventTag := some .supplies) (level := .state)
      (bearer := .consumer) (statute := "Pohnpei Code 2012, 12 PC 2-102 (on the first commercial sale of merchandise in Pohnpei)")]
  else []

/-- Session 11: kept for a re-cite; not run (year-in-force audit, grade C). -/
def familiesPre11 : List Family :=
  [{ name := "5112 Pohnpei sales tax; 5120 national import duties", covers := [.salesTax, .goodsOther],
     run := fun _ g _ => basketCharges g.consumption ++ businessCharges g }]

/-! ## National import duties, 2025 and 2026
PL 13-60 section 1 replaces 54 F.S.M.C. 221; effective 2005-01-01 (section 3).
Official enacted PDF and DOFA consolidated copy, versions/hashes/conditions: owners/FM/IMPORT_REVIEW.md.
The historical inactive functions above retain the pre-amendment text and are not used by this family.
* §221(1): "$0.025 per cigarette ... increase by $0.005 ... 2007, 2009, 2011, 2013 and 2015": $0.05 in both years.
* §221(2): other tobacco "fifty percent ad valorem"; §221(4): beverages "twenty five percent ad valorem",
  except "fruit juice content of twenty five percent or more by volume ... three percent ad valorem".
* §221(5): beer "$0.25 per 12 fluid ounces"; §221(6): spirits "twelve dollars per gallon";
  §221(7): wine "thirty percent ad valorem"; §221(9): gasoline/diesel "five cents per gallon".
* §221(8): "foodstuffs for human consumption ... three percent ad valorem", but "fresh and frozen fish and
  seafood ... twenty five percent ad valorem". Coffee/tea/drink preparations remain §221(4), 25%.
* §221(3): perfumery/cosmetics/toiletries "not having medicinal properties ... twenty five percent ad valorem";
  §221(10): "laundry bar soap ... twenty five percent ad valorem"; §221(11): "all other imported products,
  except those specified above ... four percent ad valorem". Product subcategories state these classifications.
  These unindexed rates apply to both 2025 and 2026; see owners/FM/IMPORT_REVIEW.md for source/version/hash.
Quantity is thousandths of a stick/litre. US-volume convention retained; NIST SP811 (2008), Appendix B.8:
1 US gallon = 3.785412 litres; 1 US fluid ounce = 29.57353 ml (published rounded conversions).
§223(1): ad valorem means CIF price: a positive customsValue supplies it; otherwise retain the stated
tax-inclusive import-price convention, excluding unmodelled state taxes and distribution margins.
Ordinary basket goods are treated as imported unless imported=false or origin=FM/domestic; the exception
fmImportDutyExempt states a fully qualified section 222 exemption/waiver/refund, not merely a low basket amount.
-/
def importBp (s : Spend) (j : Lean.Json := Lean.Json.null) : Int :=
  match s.good with
  | .nonAlcoholic => if TaxKernel.K.«fruitJuiceBp».int j ≥ 2500 then 300 else 2500
  | .wine => 3000
  | .tobaccoOther => 5000
  | .food => if ["freshFish", "frozenFish", "freshSeafood", "frozenSeafood", "coffee", "coffeeGreen",
      "coffeeRoasted", "coffeeExtract", "tea", "drinkMix", "drinkPreparation"].contains (TaxKernel.K.«sub».str j) then 2500 else 300
  | .clothing | .medicines | .books | .newspapers | .heatingOil | .gas => 400
  | .other | .recreation => if ["perfumery", "cosmetics", "toiletries", "laundryBarSoap"].contains (TaxKernel.K.«sub».str j) then 2500 else 400
  | _ => 0

/-- Heating-oil classification remains unresolved: the broad consumption category does not establish the
    residual product class in section 221(11). No current regulatory fuel classification is asserted.
    Both-year scope and sources: owners/FM/HEATING_SCOPE_REVIEW.md.
    The general food class means ordinary food, with named statutory exceptions. A mixed/unspecified other
    category cannot establish merchandise or its tariff. Subclasses carry product facts, not tax elections. -/
def importClassKnown (s : Spend) (j : Lean.Json) : Bool :=
  let sub := TaxKernel.K.«sub».str j
  match s.good with
  | .heatingOil => false
  | .food => ["", "ordinaryFood", "rice", "flour", "freshCitrus", "cannedFish", "freshFish", "frozenFish",
      "freshSeafood", "frozenSeafood", "coffee", "coffeeGreen", "coffeeRoasted", "coffeeExtract", "tea",
      "drinkMix", "drinkPreparation"].contains sub
  | .nonAlcoholic => ["", "softDrink", "drinkMix", "drinkPreparation", "coffee", "tea", "juice", "fruitJuice"].contains sub
  | .other | .recreation => ["generalMerchandise", "perfumery", "cosmetics", "toiletries", "laundryBarSoap", "medicinalPreparation"].contains sub
  | _ => true

def importSpecific (g : Good) : Int × Int :=
  match g with
  | .cigarettes => (1, 20)
  | .beer => (25000000, 35488236)
  | .spirits => (12000000, 3785412)
  | .petrol | .diesel => (50000, 3785412)
  | _ => (0, 1)

def importInScope (s : Spend) (j : Lean.Json) : Bool :=
  (importBp s j > 0 || (importSpecific s.good).1 > 0) &&
  TaxKernel.K.«imported».bool j true && !( ["FM", "fm", "domestic"].contains (TaxKernel.K.«origin».str j)) &&
  !(TaxKernel.K.«fmImportDutyExempt».bool j)

def importReady (s : Spend) (j : Lean.Json) : Bool :=
  importClassKnown s j && ((importSpecific s.good).1 == 0 || s.quantity > 0) &&
  (s.good != .nonAlcoholic ||
    (0 ≤ TaxKernel.K.«fruitJuiceBp».int j && TaxKernel.K.«fruitJuiceBp».int j ≤ 10000 &&
      (!( ["juice", "fruitJuice"].contains (TaxKernel.K.«sub».str j)) || (j.getObjVal? TaxKernel.K.«fruitJuiceBp».name).isOk)))

def dutyIn25 (s : Spend) (j : Lean.Json := Lean.Json.null) : Int :=
  let (n, d) := importSpecific s.good
  let bp := importBp s j
  let adv := if TaxKernel.K.«customsValue».int j > 0 then divR .down (TaxKernel.K.«customsValue».int j * bp) BP
    else divR .down (pos s.amount * bp) (BP + bp)
  divR .down (pos s.quantity * n) (d * 1000) + adv

def families : List Family :=
  [{ name := "5120 FSM national import duties", covers := [.goodsOther],
     run := fun _ g _ => g.consumption.zipIdx.filterMap fun (s, k) =>
       let j := (TaxKernel.K.«consumption».arr g.raw).toList.getD k Lean.Json.null
       if importInScope s j && importReady s j then
         some (charge .goodsOther "FSM national import duties" s.amount id (fun _ => dutyIn25 s j)
           (event := s.good.name) (bearer := .consumer)
           (statute := "54 F.S.M.C. 221 (1)-(11), as replaced by PL13-60 §1 effective 2005-01-01; §223 CIF value; 2025/2026 scheduled rates"))
       else none }]

def absent : List Absent :=
  [{ oecd := .vat, why := "no value added tax: FSM Code Title 54 levies income, gross revenue and import taxes only; sales taxes are state taxes (Pohnpei Code 2012, 12 PC 2-102)" }]

def notes : List String := ["FM national import duties: enacted PL13-60 §1 and DOFA consolidated §221; prior held fsmlaw chapter omits the amendment. State sales tax not modelled."]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if !g.consumption.isEmpty || g.entity == .company then
    ["state sales taxes of Pohnpei, Chuuk, Kosrae and Yap are not modelled: current state/year texts not established"] else []) ++
  (if !g.consumption.isEmpty then
    ["national import duties: ordinary lines treated as imports unless stated domestic; customsValue is CIF when positive, otherwise tax-inclusive import-price approximation; state taxes/margins excluded; section 222 requires qualified exemption facts",
     "national import duties: ordinary food excludes named statutory exceptions; unclassified other/recreation or ambiguous food subcategories are unsupported; US-volume conversion uses NIST rounded table values"] else []) ++
  g.consumption.zipIdx.filterMap fun (s, k) =>
    let j := (TaxKernel.K.«consumption».arr g.raw).toList.getD k Lean.Json.null
    if importInScope s j && !importReady s j then
      some (if s.good == .heatingOil then
        s!"national import duty, line {k + 1} (heatingOil): product and current tariff classification unresolved; no charge computed"
      else
        s!"national import duty, line {k + 1} ({s.good.name}): product classification, positive quantity or valid fruit-juice percentage needed; no charge computed")
    else none

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard salesTaxIn { good := .clothing, amount := 1050 } == 50
#guard salesTaxIn { good := .beer, amount := 1250 } == 250
#guard salesTaxIn { good := .rent, amount := 1000 } == 0
-- 1 562.5 of cigarettes: before the 25 % sales tax 1 250, before the 25 % duty 1 000, duty 250
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dutyIn { good := .cigarettes, amount := 1562 } == 249
-- 10 litres of spirits: $10 per gallon = 26.4 dollars
#guard dutyIn { good := .spirits, amount := 400, quantity := 10000 } == 26
#guard absent.length == 1
-- PL13-60 examples: compilation guards, not independent referee evidence.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dutyIn25 { good := .cigarettes, amount := 1250, quantity := 1000000 } == 50
#guard dutyIn25 { good := .tobaccoOther, amount := 1500 } == 500
#guard dutyIn25 { good := .wine, amount := 1300 } == 300
#guard dutyIn25 { good := .beer, amount := 1250, quantity := 5000 } == 3
#guard dutyIn25 { good := .spirits, amount := 400, quantity := 10000 } == 31
#guard dutyIn25 { good := .petrol, amount := 150, quantity := 100000 } == 1
#guard importReady { good := .beer, amount := 1250 } Lean.Json.null == false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dutyIn25 { good := .food, amount := 1030 } == 30
#guard dutyIn25 { good := .clothing, amount := 1040 } == 40
#guard importReady { good := .other, amount := 1040 } Lean.Json.null == false

/- Statute pins, 54 F.S.M.C. 221 as replaced by PL13-60 §1 (DoFA consolidated text owners/FM/law/dofa_duties.txt,
   sha256 92c19723...), in force 2025 and 2026. Ad valorem on a tax-inclusive amount: floor(a*bp/(10000+bp)).
   Specific duties: quantity in thousandths of a unit. Expected values worked by hand: -/
-- provenance: statute (54 FSMC 221(5) beer "twenty five cents per twelve fluid ounces": 123456 l / 0.35488236 l = 347878.5 units x $0.25 = 86969.6 -> 86969)
#guard dutyIn25 { good := .beer, amount := 500000, quantity := 123456000 } == 86969
-- provenance: statute (54 FSMC 221(6) spirits "$12 per gallon": 54321 l / 3.785412 = 14350.1 gal x 12 = 172201.2 -> 172201)
#guard dutyIn25 { good := .spirits, amount := 0, quantity := 54321000 } == 172201
-- provenance: statute (54 FSMC 221(9) gasoline/diesel "five cents per gallon": 987654 l / 3.785412 = 260912 gal x 0.05 = 13045.6 -> 13045)
#guard dutyIn25 { good := .petrol, amount := 0, quantity := 987654000 } == 13045
-- provenance: statute (54 FSMC 221(1) cigarettes $0.05 per stick: 1234567 sticks x 0.05 = 61728.35 -> 61728; no ad valorem)
#guard dutyIn25 { good := .cigarettes, amount := 0, quantity := 1234567000 } == 61728
-- provenance: statute (54 FSMC 221(7) wine "thirty percent ad valorem": 1234567 x 3000/13000 = 284900.08 -> 284900)
#guard dutyIn25 { good := .wine, amount := 1234567 } == 284900
-- provenance: statute (54 FSMC 221(2) other tobacco fifty percent: 2345678 x 5000/15000 = 781892.7 -> 781892)
#guard dutyIn25 { good := .tobaccoOther, amount := 2345678 } == 781892
-- provenance: statute (54 FSMC 221(8) food three percent: 987654 x 300/10300 = 28766.6 -> 28766)
#guard dutyIn25 { good := .food, amount := 987654 } == 28766
-- provenance: statute (54 FSMC 221(8) fresh/frozen fish and seafood twenty five percent: 987654 x 2500/12500 = 197530.8 -> 197530)
#guard dutyIn25 { good := .food, amount := 987654 } (Lean.Json.mkObj [("sub", "frozenFish")]) == 197530
-- provenance: statute (54 FSMC 221(11) all other imported products four percent: 987654 x 400/10400 = 37986.3 -> 37986)
#guard dutyIn25 { good := .clothing, amount := 987654 } == 37986
#guard dutyIn25 { good := .other, amount := 987654 } (Lean.Json.mkObj [("sub", "generalMerchandise")]) == 37986
-- provenance: statute (54 FSMC 221(3)/(10) perfumery, laundry bar soap twenty five percent: 987654 x 2500/12500 = 197530)
#guard dutyIn25 { good := .other, amount := 987654 } (Lean.Json.mkObj [("sub", "perfumery")]) == 197530
#guard dutyIn25 { good := .other, amount := 987654 } (Lean.Json.mkObj [("sub", "laundryBarSoap")]) == 197530
-- provenance: statute (54 FSMC 221(4) non-alcoholic beverages 25 %; fruit juice of at least 25 % -> 3 %: 987654 x 2500/12500 = 197530; 987654 x 300/10300 = 28766)
#guard dutyIn25 { good := .nonAlcoholic, amount := 987654 } (Lean.Json.mkObj [("fruitJuiceBp", (2499 : Int))]) == 197530
#guard dutyIn25 { good := .nonAlcoholic, amount := 987654 } (Lean.Json.mkObj [("fruitJuiceBp", (2500 : Int))]) == 28766
-- provenance: statute (54 FSMC 223(1) CIF value: customsValue 765432 x 30 % (wine) = 229629.6 -> 229629)
#guard dutyIn25 { good := .wine, amount := 1000000 } (Lean.Json.mkObj [("customsValue", (765432 : Int))]) == 229629
-- provenance: statute (importReady: fruit-juice percentage must lie in 0..10000 bp; 10001 is not a percentage)
#guard importReady { good := .nonAlcoholic, amount := 1000 } (Lean.Json.mkObj [("fruitJuiceBp", (10000 : Int))]) == true
#guard importReady { good := .nonAlcoholic, amount := 1000 } (Lean.Json.mkObj [("fruitJuiceBp", (10001 : Int))]) == false
/- Exact-boundary pins for the specific-duty conversions (NIST SP811 B.8: 1 US gal = 3.785412 l, 1 US fl oz =
   29.57353 ml, so 12 fl oz = 0.35488236 l). Quantities in thousandths of a litre, results floored to $. -/
-- provenance: statute (221(5): 8872.059 l = exactly 25000 x 12 fl oz -> 25000 x $0.25 = 6250; 26616.176 l = 74999.997 units -> 18749.999 -> 18749; 35488.235 l -> 24999.999 -> 24999)
#guard dutyIn25 { good := .beer, amount := 0, quantity := 8872059 } == 6250
#guard dutyIn25 { good := .beer, amount := 0, quantity := 26616176 } == 18749
#guard dutyIn25 { good := .beer, amount := 0, quantity := 35488235 } == 24999
-- provenance: statute (221(6): 315.451 l = 83.3333 gal x $12 = 1000.0; 3785.411 l = 999.99974 gal -> 11999.997 -> 11999; 12302.588 l -> 38999.997 -> 38999)
#guard dutyIn25 { good := .spirits, amount := 0, quantity := 315451 } == 1000
#guard dutyIn25 { good := .spirits, amount := 0, quantity := 3785411 } == 11999
#guard dutyIn25 { good := .spirits, amount := 0, quantity := 12302588 } == 38999
-- provenance: statute (221(9): 1892.706 l = 500 gal x $0.05 = 25; 1892.705 l -> 24.99999 -> 24; 3785.411 l -> 49.99999 -> 49)
#guard dutyIn25 { good := .diesel, amount := 0, quantity := 1892706 } == 25
#guard dutyIn25 { good := .diesel, amount := 0, quantity := 1892705 } == 24
#guard dutyIn25 { good := .petrol, amount := 0, quantity := 3785411 } == 49

end FmGlobal.Consumption
