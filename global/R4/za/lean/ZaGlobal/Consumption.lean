import ZaGlobal.Sub
import R4Common
import R4Common.K21
import R4Common.Dated
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# South Africa 2025: VAT (5111) and excises (5121) (generated from `R4/specs/za.json` by `R4/tools/gen_country.py`)

Sources: SARS web pages saved locally (`world/B02-g20/za/law/sars_intdiv.html`); the acts held by Global law are not reached (GL) in this pass. Amending acts fetched from sars.gov.za (redirects to wp-content/uploads/Legal/AmendActs/*.pdf), saved in `global/R4/fetch/za8/` with SHA256SUMS and layout text.

Act 21 of 2018 s. 9 (1) (a): section 7 (1) of the VAT Act is amended so that the tax is "calculated at the rate of [14] 15 per cent on the value of the supply concerned or the importation". Act 3 of 2026 s. 13 (1): "Despite (a) section 7(4) of the Value-Added Tax Act, 1991; and (b) the announcement by the Minister of Finance on 12 March 2025 in the national annual budget ... the alteration of the VAT rate specified in section 7 of that Act, 1991, does not come into effect"; (2) deemed in effect from 1 May 2025. So 15 % applied throughout 2025.

2024/2025 rates: SA Act 45 of 2024 s. 1 (2) ('deemed to have come into operation on 21 February 2024') and Part I: '104.10.20 2203.00.90 Other R135.89/li aa', '104.15.03 2204.21.41 ... R5.57/li', '104.23.05 2208.30.10 ... R274.39/li aa', '104.30.07 2402.20.90 Other R10.89/10 cigarettes'; 2025/2026 rates: SA Act 3 of 2026 s. 4 (2) (12 March 2025) and Sch. II: R145.07/li aa, R5.95/li, R292.91/li aa, R11.40/10 (R4/fetch/za8/act-45-of-2024.txt, act-3-of-2026.txt). Each rate applies on its window; an undated line bears each on its share of the year (70/365 and 295/365).
-/

namespace ZaGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Value Added Tax", standard := 1500, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vatLegacy : Family := R4.vatFamily vatX "Value-Added Tax Act 89 of 1991 s. 7 (1) as amended by the Rates and Monetary Amounts and Amendment of Revenue Laws Act 21 of 2018 s. 9 (15 % from 1 April 2018); the 2025 budget increase did not take effect (Act 3 of 2026 s. 13, deemed from 1 May 2025)"

/-- VATAct89/1991 ss2(f),7,12(a,b,c,g),13(2)(a),14(3),(5)(b), official
https://www.gov.za/sites/default/files/gcis_document/201505/act-89-1991s.pdf
Act21/2018s9 supplies15percent; Act3/2026s13 retrospectively cancels proposed
2025increase. SARS VAT404Issue15 corroborates continuing qualified exemptions
and private imports. No consolidated2025 text claim. Registration thresholds,
credits, childcare, food schedules and small service imports require further law.
Imported amount is the foreign consideration, not a VAT-inclusive domestic price. -/
def zaDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def zaLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str line
  if date == "" then TaxKernel.K.«date».str g.raw else date

def zaRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "zaOrdinaryDomestic" => some 1500
  | .rent, "zaResidentialDwellingLease" => some 0
  | .transport, "zaDomesticRoadRailFare" => some 0
  | .financial, "zaCreditInterestOnly" => some 0
  | .other, "zaDonatedGoodsAssociation" => some 0
  | .other, "zaManufacturedDonatedMaterialsAtLeast80" => some 0
  | .other, "zaManufacturedDonatedMaterialsUnder80" => some 1500
  | _, _ => none

def zaDomesticDue (good : Good) (line : Lean.Json) (value : Int) (inclusive : Bool) : Option Int := do
  let bp ← zaRate good (TaxKernel.K.«sub».str line)
  some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def zaBasketLine (good : Good) (line : Lean.Json) (value : Int) (date : String) : Option Int :=
  if !zaDate date || value < 0 then none else
  let sub := TaxKernel.K.«sub».str line
  if !TaxKernel.K.«imported».bool line false then zaDomesticDue good line value true else
  if sub == "zaImportedPrivateServices" && (good == .other || good == .books)
    && TaxKernel.K.«foreignSupplierNotRegistered».bool line false then
    let market := TaxKernel.K.«openMarketValue».int line (-1)
    if market < 0 || max value market <= 100 then none else
    some (divR .down ((max value market)*1500) BP)
  else if sub == "zaRegulatedForeignUniversity" && good == .education
    && TaxKernel.K.«foreignSupplierNotRegistered».bool line false then some 0
  else if sub == "zaGoodsImportOutsideSACU" && good == .other
    && TaxKernel.K.«vatImportNoExemption».bool line false then
    let customs := TaxKernel.K.«customsValue».int line (-1)
    let duty := TaxKernel.K.«customsDuty».int line (-1)
    if customs < 0 || duty < 0 then none else
    some (divR .down ((customs*110+duty*100)*15) 10000)
  else none

def zaBasketActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«consumption».arr g.raw).any (fun line => (TaxKernel.K.«sub».str line).startsWith "za")

def zaBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    zaBasketLine s.good line s.amount (zaLineDate line g)

def zaBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && zaDate (TaxKernel.K.«date».str g.raw) && (zaBasketAmounts g).all (·.isSome)

def zaBusinessActive (g : CanonGlobal) : Bool :=
  TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name) == "zaRegistered2025"

def zaBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if s.net < 0 || s.exported || !zaDate (zaLineDate line g) then none else
    zaDomesticDue s.good line s.net false

def zaBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && zaDate (TaxKernel.K.«date».str g.raw) && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (zaBusinessAmounts g).all (·.isSome)

def zaStatute : String := "VATAct89/1991ss2f/7/12a-b-c-g/13(2a)/14(3,5b);Act21/2018s9;Act3/2026s13retroactive2025;qualifiedSARS404Issue15corroboration https://www.gov.za/sites/default/files/gcis_document/201505/act-89-1991s.pdf"

/-- Tab vatclass (1 Dec 2026): VAT Act 89 of 1991 s. 11 (1) (j) zero-rates the goods in Schedule 2 Part B. Item 1:
brown bread (marketed as brown bread, at least 50 % brown bread meal or brown bread wheat flour, loaf over 100 g; SARS
BGR 46); white bread is not listed. Item 22 (from 1 April 2019): sanitary towels (pads); tampons, menstrual cups and
period underwear do not fall under it (SARS BGR 49). Basket lines `food`/`"brownBread"` and `other`/`"sanitaryPads"`
are charged at 0 %; the rest of the basket as before. -/
/- BL-ZA-01 (2 Dec 2026): the other basic foodstuffs of Schedule 2 Part B, as SARS lists them (VAT 404 Guide for
Vendors, Issue 15, para 6.3.1: "brown bread; brown bread flour (excluding wheaten bran); hens eggs; dried beans; maize
meal; pilchards in tins or cans; milk, cultured milk, milk powder and dairy powder blend; dried mealies and mealie
rice; samp; fresh vegetables and fruit; lentils; rice; vegetable cooking oil (excluding olive oil); edible legumes and
pulses of leguminous plants"). The zero rate does not apply to food prepared for immediate consumption (a
`restaurants` line stays at 15 %). The Act's item wording was not opened (the gov.za copy is an unreadable scan). -/
def zeroRatedFoodSubs : List String :=
  ["brownBread", "brownBreadFlour", "eggs", "driedBeans", "maizeMeal", "tinnedPilchards", "pilchards", "milk",
   "culturedMilk", "milkPowder", "dairyPowderBlend", "driedMealies", "mealieRice", "samp", "vegetables", "fruit",
   "freshVegetables", "freshFruit", "lentils", "rice", "vegetableOil", "legumes"]

def zeroRatedLine (s : Spend) (x : SpendX) : Bool :=
  (s.good == .food && zeroRatedFoodSubs.contains x.sub) || (s.good == .other && ZaGlobal.ZaSub.ofText x.sub == ZaGlobal.ZaSub.«sanitaryPads»)

def zeroRatedLines (g : CanonGlobal) : List Spend := ((consumptionX g).filter fun (s, x) => zeroRatedLine s x).map (·.1)

/-- The basket without the zero-rated lines (only the 5111 family sees it). -/
def withoutZeroRated (g : CanonGlobal) : CanonGlobal :=
  if (zeroRatedLines g).isEmpty then g
  else { g with consumption := ((consumptionX g).filter fun (s, x) => !zeroRatedLine s x).map (·.1) }

def zeroRatedCharges (g : CanonGlobal) : List Charge :=
  let zs := zeroRatedLines g
  if zs.isEmpty then [] else
  [charge .vat vatX.name (isum (zs.map (·.amount))) id (fun _ => 0) (eventTag := some .basket) (bearer := .consumer)
    (statute := "VAT Act 89 of 1991 s. 11 (1) (j), Sch. 2 Part B (basic foodstuffs: brown bread, maize meal, rice, milk, eggs, fresh fruit and vegetables, dried beans, lentils, samp, mealie rice, tinned pilchards, milk powder, vegetable oil, legumes; SARS VAT 404 para 6.3.1), item 22 (sanitary towels (pads), from 1 April 2019): zero rate (food lines with one of those sub-categories, other/sanitaryPads)")]

def vat : Family :=
  { name := vatLegacy.name, covers := [.vat], run := fun es g rs =>
    let old := vatLegacy.run es (withoutZeroRated g) rs ++ zeroRatedCharges g
    (if zaBasketActive g then
      if !zaBasketReady g || g.consumption.isEmpty then [] else
      [charge .vat vatX.name (isum (g.consumption.map (·.amount))) id
        (fun _ => isum ((zaBasketAmounts g).map (·.getD 0)))
        (eventTag := some .basket) (bearer := .consumer) (statute := zaStatute)]
    else old.filter (fun c => !c.isEvent .supplies)) ++
    (if zaBusinessActive g && g.entity == .company then
      if !zaBusinessReady g || g.company.sales.isEmpty then [] else
      [charge .vat vatX.name (isum (g.company.sales.map (·.net))) id
        (fun _ => isum ((zaBusinessAmounts g).map (·.getD 0)))
        (eventTag := some .supplies) (bearer := .consumer) (statute := zaStatute)]
    else old.filter (fun c => c.isEvent .supplies)) }


-- the standard rate as printed: 15 % inside a tax-inclusive 11500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11500 } == 1500
-- tab vatclass: brown bread and pads at 0 %, white bread and tampons at 15 %
#guard zeroRatedLine { good := .food, amount := 100 } { sub := "brownBread" } == true
#guard zeroRatedLine { good := .food, amount := 100 } {} == false
#guard zeroRatedLine { good := .other, amount := 100 } { sub := "sanitaryPads" } == true
#guard zeroRatedLine { good := .other, amount := 100 } { sub := "tampons" } == false
def accises : List R4.Exc :=
  [ { good := .beer, name := "Excise duty beer (malt)", perUnitNum := 135890, perUnitDen := 1000, vatBp := 1500, onPureAlcohol := true, statute := "Sch. 1 Part 2A 104.10.20 (2203.00.90) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R135.89 per litre of absolute alcohol" },
    { good := .beer, name := "Excise duty beer (malt)", perUnitNum := 145070, perUnitDen := 1000, vatBp := 1500, onPureAlcohol := true, statute := "Sch. 1 Part 2A 104.10.20 (2203.00.90) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R145.07 per litre of absolute alcohol" },
    { good := .wine, name := "Excise duty unfortified wine", perUnitNum := 5570, perUnitDen := 1000, vatBp := 1500, minAbvBp := 449, maxAbvBp := 1650, statute := "Sch. 1 Part 2A 104.15.03 (2204.21.41) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R5.57 per litre" },
    { good := .wine, name := "Excise duty unfortified wine", perUnitNum := 5950, perUnitDen := 1000, vatBp := 1500, minAbvBp := 449, maxAbvBp := 1650, statute := "Sch. 1 Part 2A 104.15.03 (2204.21.41) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R5.95 per litre" },
    { good := .spirits, name := "Excise duty spirits (whisky)", perUnitNum := 274390, perUnitDen := 1000, vatBp := 1500, onPureAlcohol := true, statute := "Sch. 1 Part 2A 104.23.05 (2208.30.10) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R274.39 per litre of absolute alcohol" },
    { good := .spirits, name := "Excise duty spirits (whisky)", perUnitNum := 292910, perUnitDen := 1000, vatBp := 1500, onPureAlcohol := true, statute := "Sch. 1 Part 2A 104.23.05 (2208.30.10) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R292.91 per litre of absolute alcohol" },
    { good := .cigarettes, name := "Excise duty cigarettes", perUnitNum := 1089, perUnitDen := 1000, vatBp := 1500, statute := "Sch. 1 Part 2A 104.30.07 (2402.20.90) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R10.89 per 10 cigarettes" },
    { good := .cigarettes, name := "Excise duty cigarettes", perUnitNum := 1140, perUnitDen := 1000, vatBp := 1500, statute := "Sch. 1 Part 2A 104.30.07 (2402.20.90) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R11.40 per 10 cigarettes" } ]
def exciseWin : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay) := [(none, (some (TaxKernel.Global.CalDay.ymd 2025 3 12))), (some (TaxKernel.Global.CalDay.ymd 2025 3 12), none), (none, (some (TaxKernel.Global.CalDay.ymd 2025 3 12))), (some (TaxKernel.Global.CalDay.ymd 2025 3 12), none), (none, (some (TaxKernel.Global.CalDay.ymd 2025 3 12))), (some (TaxKernel.Global.CalDay.ymd 2025 3 12), none), (none, (some (TaxKernel.Global.CalDay.ymd 2025 3 12))), (some (TaxKernel.Global.CalDay.ymd 2025 3 12), none)]
/-- the rates with their date windows (kernel 2.1 `ExciseRule.validFrom/validTo`; an undated line is taken for the window's share of the year) -/
def accisesD : List ExciseRule := (accises.zip exciseWin).map fun (e, w) => { e.toRule with validFrom := w.1, validTo := w.2 }
def excise : Family := exciseRuleFamily "Specific excise duties (Schedule 1 Part 2A)" accisesD
def excT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- Sch. 1 Part 2A 104.10.20 (2203.00.90) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R135.89 per litre of absolute alcohol: dated 2025-01-01 (inside 1 Jan-2025-03-12): 6
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-01-01\"}]}")).map (·.due) == [6]
-- undated 365 000 paid for 365 units: 70/365 of the year -> 70000 for 70 units -> 475
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":365000,\"quantity\":365000,\"abvBp\":500}]}")).map (·.due) == [475]
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-03-12\"}]}")).map (·.due) == []
-- Sch. 1 Part 2A 104.10.20 (2203.00.90) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R145.07 per litre of absolute alcohol: dated 2025-03-12 (inside 2025-03-12-31 Dec): 7
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-03-12\"}]}")).map (·.due) == [7]
-- undated 365 000 paid for 365 units: 295/365 of the year -> 295000 for 295 units -> 2139
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":365000,\"quantity\":365000,\"abvBp\":500}]}")).map (·.due) == [2139]
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Sch. 1 Part 2A 104.15.03 (2204.21.41) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R5.57 per litre: dated 2025-01-01 (inside 1 Jan-2025-03-12): 5
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-01-01\"}]}")).map (·.due) == [5]
-- undated 365 000 paid for 365 units: 70/365 of the year -> 70000 for 70 units -> 389
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":365000,\"quantity\":365000,\"abvBp\":1200}]}")).map (·.due) == [389]
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-03-12\"}]}")).map (·.due) == []
-- Sch. 1 Part 2A 104.15.03 (2204.21.41) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R5.95 per litre: dated 2025-03-12 (inside 2025-03-12-31 Dec): 5
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-03-12\"}]}")).map (·.due) == [5]
-- undated 365 000 paid for 365 units: 295/365 of the year -> 295000 for 295 units -> 1755
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":365000,\"quantity\":365000,\"abvBp\":1200}]}")).map (·.due) == [1755]
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Sch. 1 Part 2A 104.23.05 (2208.30.10) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R274.39 per litre of absolute alcohol: dated 2025-01-01 (inside 1 Jan-2025-03-12): 109
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-01-01\"}]}")).map (·.due) == [109]
-- undated 365 000 paid for 365 units: 70/365 of the year -> 70000 for 70 units -> 7682
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":365000,\"quantity\":365000,\"abvBp\":4000}]}")).map (·.due) == [7682]
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-03-12\"}]}")).map (·.due) == []
-- Sch. 1 Part 2A 104.23.05 (2208.30.10) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R292.91 per litre of absolute alcohol: dated 2025-03-12 (inside 2025-03-12-31 Dec): 117
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-03-12\"}]}")).map (·.due) == [117]
-- undated 365 000 paid for 365 units: 295/365 of the year -> 295000 for 295 units -> 34563
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":365000,\"quantity\":365000,\"abvBp\":4000}]}")).map (·.due) == [34563]
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Sch. 1 Part 2A 104.30.07 (2402.20.90) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R10.89 per 10 cigarettes: dated 2025-01-01 (inside 1 Jan-2025-03-12): 1
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 6 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-01-01\"}]}")).map (·.due) == [1]
-- undated 365 000 paid for 365 units: 70/365 of the year -> 70000 for 70 units -> 76
#guard (exciseRuleCharges [accisesD.getD 6 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":365000,\"quantity\":365000,\"abvBp\":0}]}")).map (·.due) == [76]
#guard (exciseRuleCharges [accisesD.getD 6 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-03-12\"}]}")).map (·.due) == []
-- Sch. 1 Part 2A 104.30.07 (2402.20.90) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R11.40 per 10 cigarettes: dated 2025-03-12 (inside 2025-03-12-31 Dec): 1
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 7 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-03-12\"}]}")).map (·.due) == [1]
-- undated 365 000 paid for 365 units: 295/365 of the year -> 295000 for 295 units -> 336
#guard (exciseRuleCharges [accisesD.getD 7 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":365000,\"quantity\":365000,\"abvBp\":0}]}")).map (·.due) == [336]
#guard (exciseRuleCharges [accisesD.getD 7 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Sch. 1 Part 2A 104.10.20 (2203.00.90) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R135.89 per litre of absolute alcohol: 10000 paid for 1 unit(s) at 5 % vol → 6
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .beer, name := "Excise duty beer (malt)", perUnitNum := 135890, perUnitDen := 1000, vatBp := 1500, onPureAlcohol := true, statute := "Sch. 1 Part 2A 104.10.20 (2203.00.90) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R135.89 per litre of absolute alcohol" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [6]
-- Sch. 1 Part 2A 104.10.20 (2203.00.90) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R145.07 per litre of absolute alcohol: 10000 paid for 1 unit(s) at 5 % vol → 7
#guard (R4.exciseCharges [{ good := .beer, name := "Excise duty beer (malt)", perUnitNum := 145070, perUnitDen := 1000, vatBp := 1500, onPureAlcohol := true, statute := "Sch. 1 Part 2A 104.10.20 (2203.00.90) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R145.07 per litre of absolute alcohol" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [7]
-- Sch. 1 Part 2A 104.15.03 (2204.21.41) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R5.57 per litre: 10000 paid for 1 unit(s) at 12 % vol → 5
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .wine, name := "Excise duty unfortified wine", perUnitNum := 5570, perUnitDen := 1000, vatBp := 1500, minAbvBp := 449, maxAbvBp := 1650, statute := "Sch. 1 Part 2A 104.15.03 (2204.21.41) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R5.57 per litre" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [5]
-- Sch. 1 Part 2A 104.15.03 (2204.21.41) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R5.95 per litre: 10000 paid for 1 unit(s) at 12 % vol → 5
#guard (R4.exciseCharges [{ good := .wine, name := "Excise duty unfortified wine", perUnitNum := 5950, perUnitDen := 1000, vatBp := 1500, minAbvBp := 449, maxAbvBp := 1650, statute := "Sch. 1 Part 2A 104.15.03 (2204.21.41) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R5.95 per litre" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [5]
-- Sch. 1 Part 2A 104.23.05 (2208.30.10) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R274.39 per litre of absolute alcohol: 10000 paid for 1 unit(s) at 40 % vol → 109
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .spirits, name := "Excise duty spirits (whisky)", perUnitNum := 274390, perUnitDen := 1000, vatBp := 1500, onPureAlcohol := true, statute := "Sch. 1 Part 2A 104.23.05 (2208.30.10) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R274.39 per litre of absolute alcohol" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [109]
-- Sch. 1 Part 2A 104.23.05 (2208.30.10) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R292.91 per litre of absolute alcohol: 10000 paid for 1 unit(s) at 40 % vol → 117
#guard (R4.exciseCharges [{ good := .spirits, name := "Excise duty spirits (whisky)", perUnitNum := 292910, perUnitDen := 1000, vatBp := 1500, onPureAlcohol := true, statute := "Sch. 1 Part 2A 104.23.05 (2208.30.10) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R292.91 per litre of absolute alcohol" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [117]
-- Sch. 1 Part 2A 104.30.07 (2402.20.90) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R10.89 per 10 cigarettes: 10000 paid for 1 unit(s) at 0 % vol → 1
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .cigarettes, name := "Excise duty cigarettes", perUnitNum := 1089, perUnitDen := 1000, vatBp := 1500, statute := "Sch. 1 Part 2A 104.30.07 (2402.20.90) (Act 45 of 2024 Part I (deemed in operation from 21 February 2024)): R10.89 per 10 cigarettes" }] [{ good := .cigarettes, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [1]
-- Sch. 1 Part 2A 104.30.07 (2402.20.90) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R11.40 per 10 cigarettes: 10000 paid for 1 unit(s) at 0 % vol → 1
#guard (R4.exciseCharges [{ good := .cigarettes, name := "Excise duty cigarettes", perUnitNum := 1140, perUnitDen := 1000, vatBp := 1500, statute := "Sch. 1 Part 2A 104.30.07 (2402.20.90) (Act 3 of 2026 Sch. II (deemed in operation from 12 March 2025)): R11.40 per 10 cigarettes" }] [{ good := .cigarettes, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [1]

def consumptionNotes (g : CanonGlobal) : List String :=
  (if (zaBasketActive g && !zaBasketReady g) || (zaBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !zaBusinessReady g) then
    ["5111 grade C: qualified2025VATfacts/dates required; ordinaryprivateimports need foreignnonregisteredsupplier and marketvalue; smallserviceimports<=100/currentamendment,inputcredits,registrationstatus,childcare and foodlists unresolved"] else []) ++
  if g.consumption.isEmpty then [] else
  (if zaBasketActive g && zaBasketReady g then [] else ["VAT Act s. 11 zero-rating (basic foodstuffs, Schedule 2 Part B) and s. 12 exemptions (financial services, residential rent, passenger transport, education) are not applied: the consolidated VAT Act was not read"]) ++ ["fuel levy (Part 5A), ad valorem duties (Part 2B) and the health promotion levy on sugary beverages are not modelled", "2024/2025 rates (Act 45 of 2024) to 11 March 2025 and 2025/2026 rates (Act 3 of 2026) from 12 March 2025, by the line's date"]

end ZaGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (ZaGlobal.zaDate "2025-01-31") && !(ZaGlobal.zaDate "2025-01-32")
#guard (ZaGlobal.zaDate "2025-02-28") && !(ZaGlobal.zaDate "2025-02-29")
#guard (ZaGlobal.zaDate "2025-03-31") && !(ZaGlobal.zaDate "2025-03-32")
#guard (ZaGlobal.zaDate "2025-04-30") && !(ZaGlobal.zaDate "2025-04-31")
#guard (ZaGlobal.zaDate "2025-05-31") && !(ZaGlobal.zaDate "2025-05-32")
#guard (ZaGlobal.zaDate "2025-06-30") && !(ZaGlobal.zaDate "2025-06-31")
#guard (ZaGlobal.zaDate "2025-07-31") && !(ZaGlobal.zaDate "2025-07-32")
#guard (ZaGlobal.zaDate "2025-08-31") && !(ZaGlobal.zaDate "2025-08-32")
#guard (ZaGlobal.zaDate "2025-09-30") && !(ZaGlobal.zaDate "2025-09-31")
#guard (ZaGlobal.zaDate "2025-10-31") && !(ZaGlobal.zaDate "2025-10-32")
#guard (ZaGlobal.zaDate "2025-11-30") && !(ZaGlobal.zaDate "2025-11-31")
#guard (ZaGlobal.zaDate "2025-12-31") && !(ZaGlobal.zaDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(ZaGlobal.zaDate "2025-13-01") && !(ZaGlobal.zaDate "2025-01-00")
-- B1 helper tests: end
