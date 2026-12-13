import MmGlobal.Sub
import MmGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import MmGlobal.FamilyIds

/-!
# Myanmar 2025: commercial tax (5112); specific goods tax (5121)

Source: Union Taxation Law, 2025 (State Administration Council Law No. 6/2025 of 31 March 2025, in force 1 April 2025,
s. 1 (b)), English version on ird.gov.mm (`storage/laws/6892fa8676198-6-2025The Union Taxation Law,.pdf`;
`mm/law/mm_utl2025.pdf`), which sets the schedules of the Commercial Tax Law (1990) under its s. 6 (s. 14); the
Commercial Tax Law English version (`mm/law/mm_ctl_en.pdf`). sha256 in `SHA256SUMS`.
* **s. 14 (b), (c), (e)**: commercial tax 5 % on the sale proceeds of goods produced and sold, on the landed value of
  imports, on trading, and on the receipts of services other than (d)-(i).
* **s. 14 (a)** goods not taxed: 1-10 rice, wheat, pulses, vegetables, fruit, fresh fish, meat and eggs, cooking oils,
  sugar, milk and dairy, fish sauce and dried fish; 21 textbooks, books, magazines, journals and newspapers;
  22, 25 traditional and FDA-registered medicines.
* **s. 14 (d)** services not taxed: 10 public transportation; 12 education; 14 healthcare (except body fitness);
  18 life insurance; 21 monetary services of banks; (h) hotel and tourism services 3 %; (f) (ii) internet 15 %.
* **s. 15 (b)**: no commercial tax unless sale proceeds or service receipts exceed 50 million kyats in a financial year:
  threshold 50 000 000.
* January to March 2025 fall under the Union Taxation Law 2024 (read in session 10, see the end): the 2025 schedules are applied to the
  whole calendar year.
* Commercial tax is booked under 5112 (the family rewrites the VAT helper's charge to `.salesTax`).

**Specific goods tax (session 6, grade A; kernel 2.4.0 price tiers)**: Union Taxation Law 2025 s. 11 (in force
1 April 2025): (a) the tax is charged on the factory sale price (domestic goods) or the landed value (imports). Table:
cigarettes 14 kyats per stick up to a sale price of 800 kyats for a pack of 20, 27 kyats for 801-1,100, 30 kyats for
1,101 and above (item 1); tobacco 60 % (2); cigars and pipe tobacco 80 % (5, 6); liquor per litre by the price per litre in
13 tiers from 261 kyats (400-2,200) to 6,320 kyats (26,401-28,600), 60 % of the price above 28,600 (8); beer 60 % (9);
wine 210 kyats (1-2,000) to 5,160 kyats (24,501-28,600) per litre in 12 tiers, 50 % above 28,600 (10).
The tier price and the ad valorem base are taken as the household's price before the specific goods tax and the 5 %
commercial tax (`priceBase := .beforeTax`, `vatBp := 500`): the factory price or landed value is not in the basket and
the distribution margin stays in it (flagged). Spirits are taken as liquor (item 8).

**January-March 2025 (session 10)**: Union Taxation Law 2024 (SAC Law No. 23/2024, in force 1 April 2024, s. 1 (b);
amended only for gold by SAC Law No. 54/2024) s. 11 (a) table: cigarettes 13 / 26 / 29 kyats per stick by the same pack
price tiers (item 1); liquor per litre from 237 kyats (400-2,000) to 5,745 kyats (22,001-24,000) in 13 tiers, 60 % above
24,000 (item 8); beer 60 % (item 9); wine from 176 kyats (1-1,400) to 4,532 kyats (19,101-22,100) in 12 tiers, 50 % above
22,100 (item 10). The 2024 table runs to 31 March 2025 and the 2025 table from 1 April 2025 (UTL 2025 s. 1 (b)); a line
with no date is split by days (90/365 and 275/365).
Commercial tax January-March 2025: UTL 2024 s. 14 (b), (c), (e) 5 %, (h) hotel and tourism services 3 %, s. 15 (b)
threshold 50 million kyats: the modelled rates and threshold are the same as in UTL 2025.
-/

namespace MmGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Commercial tax", standard := 500, reduced := 300, threshold := 50000000,
    classOf := fun gd => match gd with
      | .food | .books | .newspapers | .medicines | .health | .education | .transport | .financial => .exempt
      | .hotels => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Union Taxation Law 2025 s. 14 (b)-(e), (h) (5 %, hotels 3 %), s. 15 (b) (50 million kyats); Commercial Tax Law 1990 s. 6"

/-- Union Taxation Law 2025 s. 11 table: price tiers `minUnitPrice < price ≤ maxUnitPrice` (kyats per pack of 20 for
cigarettes, per litre otherwise), on the price before this tax and the 5 % commercial tax. -/
def mmSgt : List ExciseRule :=
  let st (item : String) : String := s!"Union Taxation Law 2025 (SAC Law No. 6/2025) s. 11 (a) table item {item}"
  let cig (lo hi r : Int) (it : String) : ExciseRule :=
    { good := .cigarettes, name := "Specific goods tax (cigarettes)", perUnitNum := r, priceQty := 20000,
      minUnitPrice := lo, maxUnitPrice := hi, priceBase := .beforeTax, vatBp := 500, statute := st it }
  let tier (g : Good) (nm it : String) (lo hi r : Int) : ExciseRule :=
    { good := g, name := nm, perUnitNum := r, minUnitPrice := lo, maxUnitPrice := hi, priceBase := .beforeTax,
      vatBp := 500, statute := st it }
  let top (g : Good) (nm it : String) (lo bp : Int) : ExciseRule :=
    { good := g, name := nm, adValoremBp := bp, valueBase := .beforeTax, minUnitPrice := lo, priceBase := .beforeTax,
      vatBp := 500, statute := st it }
  let liq := [(399, 2200, 261), (2200, 4200, 686), (4200, 6600, 1172), (6600, 8800, 1646), (8800, 11000, 2138),
    (11000, 13200, 2632), (13200, 15400, 3125), (15400, 17600, 3619), (17600, 19800, 4113), (19800, 22000, 4607),
    (22000, 24200, 5101), (24200, 26400, 5799), (26400, 28600, 6320)]
  let wine := [(0, 2000, 210), (2000, 3500, 510), (3500, 5000, 810), (5000, 6500, 1147), (6500, 8000, 1635),
    (8000, 10000, 2085), (10000, 12000, 2521), (12000, 14000, 2985), (14000, 17500, 3435), (17500, 21000, 3960),
    (21000, 24500, 4560), (24500, 28600, 5160)]
  [cig (-1) 800 14 "1 (a)", cig 800 1100 27 "1 (b)", cig 1100 (-1) 30 "1 (c)"]
  ++ liq.map (fun (lo, hi, r) => tier .spirits "Specific goods tax (liquor)" "8 (a)-(m)" lo hi r)
  ++ [top .spirits "Specific goods tax (liquor)" "8 (n)" 28600 6000]
  ++ wine.map (fun (lo, hi, r) => tier .wine "Specific goods tax (wine)" "10 (a)-(l)" lo hi r)
  ++ [top .wine "Specific goods tax (wine)" "10 (m)" 28600 5000,
      { good := .beer, name := "Specific goods tax (beer)", adValoremBp := 6000, valueBase := .beforeTax, vatBp := 500,
        statute := st "9" }]

/-- Union Taxation Law 2024 (SAC Law No. 23/2024) s. 11 (a) table, in force to 31 March 2025 (UTL 2025 from 1 April). -/
def mmSgt24 : List ExciseRule :=
  let st (item : String) : String := s!"Union Taxation Law 2024 (SAC Law No. 23/2024) s. 11 (a) table item {item} (to 31 March 2025)"
  let cig (lo hi r : Int) (it : String) : ExciseRule :=
    { good := .cigarettes, name := "Specific goods tax (cigarettes)", perUnitNum := r, priceQty := 20000,
      minUnitPrice := lo, maxUnitPrice := hi, priceBase := .beforeTax, vatBp := 500, statute := st it, validTo := some (TaxKernel.Global.CalDay.ymd 2025 4 1) }
  let tier (g : Good) (nm it : String) (lo hi r : Int) : ExciseRule :=
    { good := g, name := nm, perUnitNum := r, minUnitPrice := lo, maxUnitPrice := hi, priceBase := .beforeTax,
      vatBp := 500, statute := st it, validTo := some (TaxKernel.Global.CalDay.ymd 2025 4 1) }
  let top (g : Good) (nm it : String) (lo bp : Int) : ExciseRule :=
    { good := g, name := nm, adValoremBp := bp, valueBase := .beforeTax, minUnitPrice := lo, priceBase := .beforeTax,
      vatBp := 500, statute := st it, validTo := some (TaxKernel.Global.CalDay.ymd 2025 4 1) }
  let liq := [(399, 2000, 237), (2000, 3600, 624), (3600, 5400, 1065), (5400, 7200, 1496), (7200, 9000, 1944),
    (9000, 10800, 2393), (10800, 12600, 2841), (12600, 14400, 3290), (14400, 16200, 3739), (16200, 18000, 4188),
    (18000, 20000, 4637), (20000, 22000, 5272), (22000, 24000, 5745)]
  let wine := [(0, 1400, 176), (1400, 2600, 440), (2600, 4100, 737), (4100, 5600, 1067), (5600, 7100, 1397),
    (7100, 8600, 1727), (8600, 10100, 2057), (10100, 11600, 2387), (11600, 13100, 2717), (13100, 16100, 3212),
    (16100, 19100, 3872), (19100, 22100, 4532)]
  [cig (-1) 800 13 "1 (a)", cig 800 1100 26 "1 (b)", cig 1100 (-1) 29 "1 (c)"]
  ++ liq.map (fun (lo, hi, r) => tier .spirits "Specific goods tax (liquor)" "8 (a)-(m)" lo hi r)
  ++ [top .spirits "Specific goods tax (liquor)" "8 (n)" 24000 6000]
  ++ wine.map (fun (lo, hi, r) => tier .wine "Specific goods tax (wine)" "10 (a)-(l)" lo hi r)
  ++ [top .wine "Specific goods tax (wine)" "10 (m)" 22100 5000,
      { good := .beer, name := "Specific goods tax (beer)", adValoremBp := 6000, valueBase := .beforeTax, vatBp := 500,
        statute := st "9", validTo := some (TaxKernel.Global.CalDay.ymd 2025 4 1) }]

/-- The UTL 2025 table from 1 April 2025 (UTL 2025 s. 1 (b)). -/
def mmSgt25 : List ExciseRule := mmSgt.map fun e => { e with validFrom := some (TaxKernel.Global.CalDay.ymd 2025 4 1), statute := e.statute ++ " (from 1 April 2025)" }

/-- UTL6/2025 s11(a): amount explicitly certifies the applicable statutory
factory/authority higher value or Management Committee specified price.
Source: https://www.ird.gov.mm/storage/laws/6892fa8676198-6-2025The%20Union%20Taxation%20Law,.pdf -/
def adminBaseLine (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  g.year == 2025 && MmGlobal.MmSub.ofText x.sub == MmGlobal.MmSub.«adminStatutoryBase» && !x.imported &&
  x.date.text >= "2025-04-01" && x.date.text < "2026-01-01" && s.quantity > 0 &&
  [Good.beer, .wine, .spirits, .cigarettes, .petrol, .diesel].contains s.good

def adminBaseRules : List ExciseRule :=
  (mmSgt25.map fun r => { r with valueBase := .retail, priceBase := .retail, vatBp := 0 }) ++
  [ { good := .petrol, name := "Specific goods tax (petrol)", adValoremBp := 500,
      statute := "Union Taxation Law6/2025 s11(a)(ii), table13:5percent of Committee specifiedprice" },
    { good := .diesel, name := "Specific goods tax (diesel)", adValoremBp := 500,
      statute := "Union Taxation Law6/2025 s11(a)(ii), table13:5percent of Committee specifiedprice" } ]

def statutoryCharges25 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    let rs := if adminBaseLine g s x then adminBaseRules else mmSgt24 ++ mmSgt25
    (rs.filter (fun r => r.appliesTo g.year s x)).map (fun r => r.toCharge g.year s x)

/-- UnionTaxationLaw6/2025ss1/14/15,qualifieddomesticcommercialtax,from1April2025. Source: https://www.ird.gov.mm/storage/laws/6892fa8676198-6-2025The%20Union%20Taxation%20Law,.pdf
Only explicitly qualified domestic categories; credits/imports unpriced. -/
def mmDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0 && date >= "2025-04-01" && date <= "2025-12-31"
  | _ => false

def mmLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str line
  if date == "" then TaxKernel.K.«date».str g.raw else date

def mmRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "mmOrdinaryDomestic" => some 500 -- 14b-c-e
  | .food, "mmRice" => some 0 -- 14a1
  | .food, "mmDairyYoghurt" => some 0 -- 14a8
  | .food, "mmProcessedNonlistedConfectionery" => some 500 -- 14b-c
  | .books, "mmPrintedFictionBooks" => some 0 -- 14a21
  | .medicines, "mmFDARegisteredMedicine" => some 0 -- 14a25
  | .health, "mmHealthcareExceptFitness" => some 0 -- 14d14
  | .health, "mmBodyFitness" => some 500 -- 14d14exclusion
  | .education, "mmEducationService" => some 0 -- 14d12
  | .insurance, "mmLifeInsurance" => some 0 -- 14d18
  | .insurance, "mmNonlifePropertyInsurance" => some 500 -- 14e
  | .financial, "mmLicensedBankMonetaryService" => some 0 -- 14d21
  | .financial, "mmNonexemptCommercialAdvisory" => some 500 -- 14e
  | .transport, "mmPublicPassengerTransport" => some 0 -- 14d10
  | .transport, "mmAirPassengerTransport" => some 0 -- 14d9
  | .transport, "mmPrivateVehicleHire" => some 500 -- 14e
  | .transport, "mmGoodsTransportNonPipeline" => some 0 -- 14d6
  | .transport, "mmPipelineTransport" => some 500 -- 14d6exclusion
  | .communication, "mmInternetService" => some 1500 -- 14fii
  | .hotels, "mmHotelTourismService" => some 300 -- 14h
  | .other, "mmPureGold" => some 300 -- 14i
  | .other, "mmQualifyingInfrastructureSale" => some 300 -- 14g
  | .electricity, "mmOffgridPrivateSmallElectricity" => some 0 -- 14d29
  | .electricity, "mmBatteryElectricVehicleCharging" => some 0 -- 14d30
  | _, _ => none

def mmBasketActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«consumption».arr g.raw).any (fun line => (TaxKernel.K.«sub».str line).startsWith "mm")

def mmBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← mmRate s.good (TaxKernel.K.«sub».str line)
    if !mmDate (mmLineDate line g) || s.amount < 0 || TaxKernel.K.«imported».bool line false || !TaxKernel.K.«ctSupplierLiable».bool line false then none
    else some (divR .down (s.amount * rate) (10000 + rate))

def mmBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && mmDate (TaxKernel.K.«date».str g.raw) && (mmBasketAmounts g).all (·.isSome)

def mmBusinessActive (g : CanonGlobal) : Bool :=
  TaxKernel.K.«ctRegime».str (g.raw.getObjValD TaxKernel.K.«company».name) == "mmDomestic2025"

def mmExemptStatus (g : CanonGlobal) : Option Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let total := TaxKernel.K.«ctThresholdGrossReceipts».int co (-1)
  let sector := TaxKernel.K.«ctSector».str co
  if total < isum (g.company.sales.map (·.net)) || total < 0 then none else
  if TaxKernel.K.«ctThresholdStatusEstablished».bool co false then
    if !TaxKernel.K.«ctNoCreditElection».bool co false || !TaxKernel.K.«ctNoOtherExemption».bool co false then none else
    if sector == "stateEnterprise" then some false else
    if sector == "private" || sector == "cooperative" then some (total <= vat.threshold) else none
  else if TaxKernel.K.«ctLiabilityEstablished».bool co false && TaxKernel.K.«ctPrivateSector».bool co false && total > vat.threshold
    then some false else none

def mmBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let raw := TaxKernel.K.«sales».arr co
  g.company.sales.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← mmRate s.good (TaxKernel.K.«sub».str line)
    let directExempt := ["mmHealthcareExceptFitness", "mmEducationService", "mmLifeInsurance",
      "mmPublicPassengerTransport", "mmAirPassengerTransport"].contains (TaxKernel.K.«sub».str line)
    let exempt ← if rate == 0 && directExempt then some true else mmExemptStatus g
    if s.exported || s.net < 0 || !mmDate (mmLineDate line g) ||
        (directExempt && TaxKernel.K.«imported».bool line false) then none
    else some (divR .down (s.net * (if exempt then 0 else rate)) 10000)

def mmBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && mmDate (TaxKernel.K.«date».str g.raw)
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (mmBusinessAmounts g).all (·.isSome)

def mmStatute : String := "UnionTaxationLaw6/2025ss1/14/15,qualifieddomesticcommercialtax,from1April2025 https://www.ird.gov.mm/storage/laws/6892fa8676198-6-2025The%20Union%20Taxation%20Law,.pdf"

def mmCharges (g : CanonGlobal) : List Charge :=
  (if mmBasketReady g && !g.consumption.isEmpty then
    [charge .salesTax vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((mmBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := mmStatute)] else []) ++
  (if g.entity == .company && mmBusinessReady g && !g.company.sales.isEmpty then
    [charge .salesTax vat.name (isum (g.company.sales.map (·.net))) id
      (fun _ => isum ((mmBusinessAmounts g).map (·.getD 0)))
      (eventTag := some .supplies) (bearer := .consumer) (statute := mmStatute)] else [])

def familiesLegacy : List Family :=
  [{ name := "5112 Commercial tax; 5121 specific goods tax", id := some MmGlobal.FamilyIds.fam5112CommercialTax5121SpecificGoodsTax, covers := [.salesTax, .excise],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [{ vat.basketCharge g.consumption vatStatute with oecd := .salesTax }])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [{ vat.businessCharge g.company vatStatute with oecd := .salesTax }] else [])
       ++ statutoryCharges25 g }]

def families : List Family :=
  familiesLegacy.map fun family =>
    { family with run := fun es g rs =>
      let old := family.run es g rs
      (old.filter (fun c => c.oecd != .salesTax ||
        (c.isEvent .basket && !mmBasketActive g) ||
        (c.isEvent .supplies && !mmBusinessActive g))) ++
      ((mmCharges g).filter (fun c => (c.isEvent .basket && mmBasketActive g) ||
        (c.isEvent .supplies && mmBusinessActive g))) }

def absent : List Absent :=
  []

def notes : List String := ["MM 5112: Union Taxation Law 2025 (SAC Law No. 6/2025) s. 14-15, schedules of the Commercial Tax Law; in force 1 April 2025", "MM 5121: Union Taxation Law 2025 s. 11 specific goods tax by price tier (kernel 2.4.0 ExciseRule tiers)", "MM 5121 (session 10): Union Taxation Law 2024 s. 11 table to 31 March 2025, UTL 2025 from 1 April 2025 (ExciseRule date windows)"]

def unsupportedLegacy (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) then ["basic foods listed in UTL 2025 s. 14 (a) 1-10 are not taxed; processed food not listed is taxed at 5 %: food modelled as not taxed"] else [])
  ++ (if g.consumption.any (fun s => s.good == .communication) then ["internet service is taxed at 15 % and SIM cards at 20,000 kyats each (UTL 2025 s. 14 (f)); communication is modelled at 5 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .insurance) then ["only life insurance is not taxed (UTL 2025 s. 14 (d) 18); insurance is modelled at 5 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .transport) then ["public transportation is not taxed (UTL 2025 s. 14 (d) 10); applied to the whole class"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => (s.good == .cigarettes || s.good == .spirits || s.good == .wine || s.good == .beer) && !adminBaseLine g s x) then ["specific goods tax: the tier price and ad valorem base are the factory sale price or landed value (UTL 2025 s. 11 (a)); the household's price before the tax and the 5 % commercial tax is used (distribution margin included)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .spirits) then ["spirits taken as liquor (item 8); liquor priced below 400 kyats per litre has no tier"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["specific goods tax on tobacco 60 %, cheroots 2 kyats each, cigars and pipe tobacco 80 % (items 2-6): the class mixes them: not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1050 } == 50
#guard vat.embedded { good := .hotels, amount := 1030 } == 30
#guard vat.embedded { good := .food, amount := 1050 } == 0
#guard vat.net { turnover := 50000000, sales := [{ good := .other, net := 50000000 }] } == 0
#guard mmSgt.length == 31
#guard (mmSgt.filter (fun e => e.appliesTo 2025 { good := .cigarettes, amount := 1000, quantity := 20000 } {})).map (·.perUnitNum) == [14]
#guard (mmSgt.filter (fun e => e.appliesTo 2025 { good := .cigarettes, amount := 2000, quantity := 20000 } {})).map (·.perUnitNum) == [30]
#guard mmSgt24.length == 31
#guard (mmSgt24.filter (fun e => e.appliesTo 2025 { good := .cigarettes, amount := 1000, quantity := 20000 } {})).map (·.perUnitNum) == [13]
#guard (mmSgt24.filter (fun e => e.appliesTo 2025 { good := .cigarettes, amount := 2000, quantity := 20000 } {})).map (·.perUnitNum) == [29]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (mmBasketActive g && !mmBasketReady g) ||
      (mmBusinessActive g && !g.company.sales.isEmpty && !mmBusinessReady g) then
    ["5112 grade C: explicit qualified domestic CommercialTax categories from 1April2025; supplier liability or established private/cooperative/State threshold status required; credits/imports unpriced"] else []) ++
  (unsupportedLegacy args g).filter (fun n => !(mmBasketActive g && mmBasketReady g &&
    (n.startsWith "basic foods listed" || n.startsWith "internet service is taxed" ||
     n.startsWith "only life insurance" || n.startsWith "public transportation")))

end MmGlobal.Consumption
