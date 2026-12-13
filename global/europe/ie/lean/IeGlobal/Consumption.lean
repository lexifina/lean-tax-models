import IeGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Ireland 2025: value-added tax (5111); dated motor-fuel excise (5121)

Source: Value-Added Tax Consolidation Act 2010, Revised Act (Law Reform Commission, revisedacts.lawreform.ie,
"Updated to 1 August 2026"; `ie/law/vatca2010.html`, sha256 in `law/SHA256SUMS`). The revision is later than 2025;
the provisions used carry their own periods or were unchanged in 2025 (grade B: the dated 2025 revision not read).
* **s. 46 (1) (c)**: "13.5 per cent of the amount on which tax is chargeable in relation to goods or services of a kind
  specified in Schedule 3" (fuel, construction, hotel and restaurant services from 1 September 2023 ...); **(ca)** 9 %
  for Schedule 3 paragraphs 7(a), 7A, 12, 12A (newspapers, sporting facilities ...); **(caa)** "during the period from
  1 May 2022 to 31 December 2030, 9 per cent in relation to goods of a kind specified in paragraph 17(2) and (3) of
  Schedule 3" (electricity, gas); s. 46 (1) (a) standard 23 %; (b) zero rate, Schedule 2 (food, books, oral
  medicines, children's clothing). Exempt, Schedule 1 (financial, insurance, medical, education, passenger transport,
  letting of residential property).
* **s. 2 (1)**: "goods threshold" means "€85,000"; "services threshold" "€42,500".


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel) (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), IE excise records for the situation on 1 July 2025 (tobacco 4094, alcohol 4091, energy 4093; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `ie/law/tedb_*.json`).
* TEDB IE manufactured tobacco (1.7.2025): 463.62 EUR per 1 000 cigarettes + 8.97 % of the retail selling price, at least 515.2 EUR per 1 000
* TEDB IE beer (1.7.2025): 22.55 EUR per hl and % vol (= per litre of pure alcohol)
* TEDB IE still wine (1.7.2025): 424.84 EUR per hl of product
* TEDB IE ethyl alcohol (1.7.2025): 4257 EUR per hl of pure alcohol
* TEDB IE energy products (1.7.2025): unleaded petrol 688.78 EUR per 1 000 l
* TEDB IE energy products (1.7.2025): gas oil used as propellant 595.68 EUR per 1 000 l


## 5121 Mineral oil tax with carbon charge, heating oil (rate from 1 May 2025) (gap pass 2) (gap pass, grade B)
Source: EC TEDB tax 4093 (Mineral oil tax), situations 1.1 and 1.7.2025 (`tools/in_gap/tedb/tax_IE_4093_*.json`).
* Finance Act 1999 Part 2 Ch. 1, Sch. 2A; TEDB IE 4093 at 1.1.2025: 199,17 EUR / 1 000 l
* Finance Act 1999 Sch. 2A; TEDB IE 4093 at 1.7.2025: 219,50 EUR / 1 000 l (the record: from 1 May 2025 the carbon charge of 63,50 EUR per tonne of CO2 applies to the other mineral oils)
-/

namespace IeGlobal.Consumption
open TaxKernel TaxKernel.Global

-- VATCA 2010 s. 2 (1) & s. 6 (1) (c)-(d), as amended by Finance Act 2024 s. 78 (eff. 1.1.2025; unchanged 2026,
-- LRC Revised Act updated to 1 August 2026): goods threshold €85,000 (>= 90% taxable goods), services threshold €42,500.
def vat : Vat :=
  { name := "Value-added tax", standard := 2300, reduced := 1350, reduced2 := 900, threshold := 85000,
    classOf := fun gd => match gd with
      | .food | .books | .medicines => .zero
      | .newspapers | .electricity | .gas => .reduced2
      | .hotels | .restaurants | .heatingOil => .reduced
      | .health | .education | .financial | .insurance | .rent | .transport => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VATCA 2010 s. 46 (1) (a) 23 %, (b) zero (Sch. 2), (c) 13.5 % (Sch. 3), (ca), (caa) 9 %; Sch. 1 (exempt); s. 2 (1) & s. 6 (1) (c)-(d) (FA 2024 s. 78) goods threshold €85,000 / services threshold €42,500"

/-- VATCA 2010 ss. 37(1), 46(1)(a): "total consideration ... but not including
value-added tax" and "23 per cent" (standard rate unchanged in 2025 and 2026;
Finance Act 2012 s. 87, effective 1 January 2012). Tax-inclusive basket amounts
retain fractional VAT until each goods category's whole-euro output. Invoice cent rounding
is not represented by the aggregate basket interface. -/
def addVatFractions (a b : Int × Int) : Int × Int :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def basketVatFraction (v : Vat) (xs : List Spend) : Int × Int :=
  xs.foldl (fun acc s =>
    let r := v.rateOf s.good
    addVatFractions acc (pos s.amount * r, BP + r)) (0, 1)

/-- Consolidate repeated records of identical goods before whole-euro conversion.
VATCA 2010 ss. 37(1), 46(1): each goods category retains its own rate and base.
The existing separate-category integer representation is retained. -/
def basketVatAmount (v : Vat) (xs : List Spend) : Int :=
  isum (((xs.map (·.good)).eraseDups).map fun good =>
    let f := basketVatFraction v (xs.filter fun s => s.good == good)
    divR .down f.1 f.2)

def basketVatCharge (v : Vat) (xs : List Spend) (statute : String) : Charge :=
  charge .vat v.name (isum (xs.map (·.amount))) id (fun _ => basketVatAmount v xs)
    (eventTag := some .basket) (bearer := .consumer)
    (statute := statute ++ "; VATCA 2010 s. 37(1): fractional VAT retained until basket output")

-- VATCA 2010 ss. 37(1), 46(1)(a): partitioning the same standard-rated
-- consideration cannot remove VAT by truncating each partition to a euro.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard basketVatAmount vat [{ good := .other, amount := 698 }]
    == basketVatAmount vat [{ good := .other, amount := 324 }, { good := .other, amount := 374 }]

def isServiceGood (gd : Good) : Bool :=
  match gd with
  | .hotels | .restaurants | .health | .education | .financial | .insurance | .rent | .transport => true
  | _ => false

/-- VATCA 2010 s. 2 (1) & s. 6 (1) (c)-(d) (FA 2024 s. 78): €85,000 where at least 90% of supply
turnover is from goods; €42,500 for services or mixed (< 90% goods). -/
def defaultThreshold (g : CanonGlobal) : Int :=
  let total := isum (g.company.sales.map (·.net))
  let goods := isum ((g.company.sales.filter (fun s => !isServiceGood s.good)).map (·.net))
  if total > 0 && goods * 10 >= total * 9 then 85000 else 42500

/-- VATCA2010 ss2,6(1)(c)-(d),6(2)(b); FinanceAct2024s78; SI69/2025reg5.
Official LawReformCommission text captured19June2025:
https://revisedacts.lawreform.ie/eli/2010/act/31/revised/en/html
EligibleGoods asserts the statutory90%goods test and excludes goods manufactured from
zero-rated materials. Prior/current turnover includes the related-person aggregation.
Waiver means a valid effective s6 election; ordinary domestic continuing business only.
The calendar-year rule is scoped from6March2025 through2026; crossing dates remain unresolved. -/
def thresholdClass (g : CanonGlobal) : String := TaxKernel.K.«vatThresholdClass».str (g.raw.getObjValD TaxKernel.K.«company».name)
def priorTurnover (g : CanonGlobal) : Int := TaxKernel.K.«vatPreviousYearTurnover».int (g.raw.getObjValD TaxKernel.K.«company».name) (-1)
def waived (g : CanonGlobal) : Bool := TaxKernel.K.«vatExemptionWaived».bool (g.raw.getObjValD TaxKernel.K.«company».name) false
def limit (g : CanonGlobal) : Int := if thresholdClass g == "eligibleGoods" then 85000 else 42500
/-- VATCA 2010 s. 2(1), s. 6(1)(c)-(d) (FA 2024 s. 78): €85,000 goods / €42,500 services. -/
def effectiveThreshold (g : CanonGlobal) : Int :=
  if thresholdClass g == "eligibleGoods" then 85000
  else if thresholdClass g == "services" then 42500
  else defaultThreshold g
def explicitReady (g : CanonGlobal) : Bool :=
  let date := (g.str? "date").getD ""
  let dateOk :=
    if g.year == 2026 then
      date == "" || (dateYear? date == some 2026 && (dayOfYear? 2026 date).isSome)
    else
      g.year == 2025 && dateYear? date == some 2025 && (dayOfYear? 2025 date).isSome && dateKey date >= 20250306
  dateOk
  && (thresholdClass g == "eligibleGoods" || thresholdClass g == "services")
  && priorTurnover g >= 0 && g.company.turnover >= 0
  && (waived g || priorTurnover g > limit g || g.company.turnover <= limit g)
  && (g.company.sales ++ g.company.inputs).all (fun s => !s.exported && decide (s.net >= 0))
def businessChargesWith (v : Vat) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  let cls := thresholdClass g
  if cls == "" || (priorTurnover g < 0 && (cls == "eligibleGoods" || cls == "services")) then
    let vEff := { v with threshold := effectiveThreshold g }
    [vEff.businessCharge g.company vatStatute]
  else
  if !explicitReady g then [] else
  let exempt := !waived g && priorTurnover g <= limit g && g.company.turnover <= limit g
  let rule := { v with threshold := 0 }
  let due := if exempt then 0 else rule.net { g.company with turnover := max 1 g.company.turnover }
  [charge .vat v.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer)
    (statute := "VATCA2010ss2/6, FinanceAct2024s78, SI69/2025reg5: eligible90%goods85000, services42500; previous/current calendar year; effective election; https://revisedacts.lawreform.ie/eli/2010/act/31/revised/en/html")]

def businessCharges (g : CanonGlobal) : List Charge := businessChargesWith vat g

def excise : Excise :=
  { rates := [
      { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 23181, perUnitDen := 50000, adValoremBp := 897, minNum := 322, minDen := 625, statute := "TEDB IE manufactured tobacco (1.7.2025): 463.62 EUR per 1 000 cigarettes + 8.97 % of the retail selling price, at least 515.2 EUR per 1 000" },
      { good := .beer, name := "Excise duty on beer", perUnitNum := 451, perUnitDen := 20, onPureAlcohol := true, statute := "TEDB IE beer (1.7.2025): 22.55 EUR per hl and % vol (= per litre of pure alcohol)" },
      { good := .wine, name := "Excise duty on still wine", perUnitNum := 10621, perUnitDen := 2500, statute := "TEDB IE still wine (1.7.2025): 424.84 EUR per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 4257, perUnitDen := 100, onPureAlcohol := true, statute := "TEDB IE ethyl alcohol (1.7.2025): 4257 EUR per hl of pure alcohol" },
      { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 34439, perUnitDen := 50000, statute := "TEDB IE energy products (1.7.2025): unleaded petrol 688.78 EUR per 1 000 l" },
      { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 3723, perUnitDen := 6250, statute := "TEDB IE energy products (1.7.2025): gas oil used as propellant 595.68 EUR per 1 000 l" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- Ordinary taxable petrol and propellant gas oil, 2025.
Finance (No.2) Act2023 s52, substituted FA1999 Schedule2:
"9 October 2024" petrol "€688.78", propellant "€595.68";
"8 October 2025" petrol "€706.14", propellant "€615.76", per1000litres.
FA1999 s95(2), as replaced by FA2016 s38(1)(c), charges at taxable release.
Carbon is included, not a second charge (s96(1A)). Undated quantities use
the existing kernel's days-per-window convention, not actual release dates.
Official source/version/hash and conditions: owners/IE/LAW_NOTES.md. -/
def fuelRules2025 : List ExciseRule :=
  [{ good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 68878, perUnitDen := 100000,
     validTo := some (TaxKernel.Global.CalDay.ymd 2025 10 8),
     statute := "FA1999 s95/96 Schedule2 as substituted by Finance(No.2)Act2023 s52: petrol EUR688.78 per1000litres,9October2024–7October2025; carbon included" },
   { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 70614, perUnitDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 10 8),
     statute := "FA1999 s95/96 Schedule2 as substituted by Finance(No.2)Act2023 s52: petrol EUR706.14 per1000litres from8October2025; carbon included" },
   { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 59568, perUnitDen := 100000,
     validTo := some (TaxKernel.Global.CalDay.ymd 2025 10 8),
     statute := "FA1999 s95/96 Schedule2 as substituted by Finance(No.2)Act2023 s52: heavy oil used as propellant EUR595.68 per1000litres,9October2024–7October2025; carbon included" },
   { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 61576, perUnitDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 10 8),
     statute := "FA1999 s95/96 Schedule2 as substituted by Finance(No.2)Act2023 s52: heavy oil used as propellant EUR615.76 per1000litres from8October2025; carbon included" }]

/-- Mineral oil tax with carbon charge, heating oil (rate from 1 May 2025) (gap pass 2; kernel 2.1 `ExciseRule` date windows). -/
def gxDated0 : ExciseRule :=
  { good := .heatingOil,   name := "Mineral oil tax (gas oil for heating, incl. carbon charge)",   perUnitNum := 19917,   perUnitDen := 100000,   validTo := some (TaxKernel.Global.CalDay.ymd 2025 5 1),   statute := "Finance Act 1999 Part 2 Ch. 1, Sch. 2A; TEDB IE 4093 at 1.1.2025: 199,17 EUR / 1 000 l" }
def gxDated1 : ExciseRule :=
  { good := .heatingOil,   name := "Mineral oil tax (gas oil for heating, incl. carbon charge)",   perUnitNum := 21950,   perUnitDen := 100000,   validFrom := some (TaxKernel.Global.CalDay.ymd 2025 5 1),   statute := "Finance Act 1999 Sch. 2A; TEDB IE 4093 at 1.7.2025: 219,50 EUR / 1 000 l (the record: from 1 May 2025 the carbon charge of 63,50 EUR per tonne of CO2 applies to the other mineral oils)" }

def gxDatedRules : List ExciseRule := [gxDated0, gxDated1]

/-- FinanceAct2005 section72 and Schedule2 as replaced by FinanceAct2024 section70 from2October2024:463.62EUR/1000 togetherwith8.97%retail,minimum515.20EUR/1000; rates confirmed in July2025officialTEDB
https://www.irishstatutebook.ie/2024/en/act/pub/0043/sec0070.html
The specific and retail components are combined before final whole-currency reporting. -/
def cigaretteDue2025PreNum (s : Spend) : Int :=
  max (pos s.quantity * 46362 * 10000 + pos s.amount * 897 * 100000 * 1000) (pos s.quantity * 51520 * 10000)

/-- Finance Act 2005 s. 72 & Sch. 2 as substituted by Finance Act 2025 (No. 18 of 2025) s. 56
(effective 8 October 2025): EUR 483.50/1000 + 8.78% retail, min EUR 533.99/1000. -/
def cigaretteDue2025PostNum (s : Spend) : Int :=
  max (pos s.quantity * 48350 * 10000 + pos s.amount * 878 * 100000 * 1000) (pos s.quantity * 53399 * 10000)

def cigaretteDue2025 (s : Spend) (date : String := "") : Int :=
  let den : Int := 100000 * 1000 * 10000
  if date != "" && date < "2025-10-08" then divR .down (cigaretteDue2025PreNum s) den
  else if date != "" then divR .down (cigaretteDue2025PostNum s) den
  else divR .down (280 * cigaretteDue2025PreNum s + 85 * cigaretteDue2025PostNum s) (365 * den)

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then excise.charges (g.consumption.filter (fun s => s.good == .cigarettes)) else
  ((consumptionX g).filter (fun (s, _) => s.good == .cigarettes)).map fun (s, x) =>
    charge .excise "Excise duty on cigarettes" s.quantity id
      (fun _ => cigaretteDue2025 s x.date.text) (event := "cigarettes") (bearer := .consumer)
      (statute := "Finance Act 2005 s. 72 & Sch. 2 as substituted by Finance Act 2024 s. 70 (to 7 Oct 2025: EUR 463.62/1000 + 8.97% retail, min EUR 515.20/1000) and Finance Act 2025 (No. 18 of 2025) s. 56 (from 8 Oct 2025: EUR 483.50/1000 + 8.78% retail, min EUR 533.99/1000); combined before floor rounding")

/-- 2025 Alcohol Products Tax rules (Finance Act 2003 s. 75 & Schedule 2; TEDB 2025-07-01 & Revenue APT table):
beer <=1.2% EUR 0.00, >1.2%..2.8% EUR 11.27/hl/%vol, >2.8% EUR 22.55/hl/%vol;
still wine <=5.5% EUR 141.57/hl, >5.5%..15% EUR 424.84/hl, >15% EUR 616.45/hl (omitted ABV default 5.5%-15%);
spirits EUR 42.57/l pure alcohol. -/
def alcoholRules2025 : List ExciseRule :=
  [{ good := .beer, name := "Excise duty on beer", maxAbvBp := 120,
     statute := "Finance Act 2003 s. 75 / Schedule 2: beer not exceeding 1.2% vol, EUR 0.00" },
   { good := .beer, name := "Excise duty on beer", minAbvBp := 120, maxAbvBp := 280,
     perUnitNum := 1127, perUnitDen := 100, onPureAlcohol := true,
     statute := "Finance Act 2003 s. 75 / Schedule 2: beer exceeding 1.2% vol but not exceeding 2.8% vol, EUR 11.27 per hl per % vol" },
   { good := .beer, name := "Excise duty on beer", minAbvBp := 280,
     perUnitNum := 2255, perUnitDen := 100, onPureAlcohol := true,
     statute := "Finance Act 2003 s. 75 / Schedule 2: beer exceeding 2.8% vol, EUR 22.55 per hl per % vol" },
   { good := .wine, name := "Excise duty on wine", minAbvBp := 0, maxAbvBp := 550,
     perUnitNum := 14157, perUnitDen := 10000,
     statute := "Finance Act 2003 s. 75 / Schedule 2: wine not exceeding 5.5% vol, EUR 141.57 per hl" },
   { good := .wine, name := "Excise duty on still wine", minAbvBp := 550, maxAbvBp := 1500,
     perUnitNum := 42484, perUnitDen := 10000,
     statute := "Finance Act 2003 s. 75 / Schedule 2: still wine exceeding 5.5% vol but not exceeding 15% vol, EUR 424.84 per hl" },
   { good := .wine, name := "Excise duty on still wine", minAbvBp := 1500,
     perUnitNum := 61645, perUnitDen := 10000,
     statute := "Finance Act 2003 s. 75 / Schedule 2: still wine exceeding 15% vol, EUR 616.45 per hl" },
   { good := .wine, name := "Excise duty on still wine", minAbvBp := -1, maxAbvBp := 0,
     perUnitNum := 42484, perUnitDen := 10000,
     statute := "Finance Act 2003 s. 75 / Schedule 2: still wine exceeding 5.5% vol but not exceeding 15% vol (ABV omitted default), EUR 424.84 per hl" },
   { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 4257, perUnitDen := 100,
     onPureAlcohol := true,
     statute := "Finance Act 2003 s. 75 / Schedule 2: spirits EUR 42.57 per litre of alcohol" }]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 VAT", covers := [.vat, .excise, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [basketVatCharge vat g.consumption vatStatute])
       ++ businessCharges g
       ++ (if g.year == 2025 then exciseRuleCharges (fuelRules2025 ++ alcoholRules2025) g
           else excise.charges (g.consumption.filter (fun s => s.good != .cigarettes)))
       ++ cigaretteCharges g
       ++ exciseRuleCharges gxDatedRules g }]

def absent : List Absent :=
  []

def notes : List String := ["IE 5111: VATCA 2010 revised (LRC, updated to 1 August 2026)", "IE 5121 gap pass: Excise duties (alcohol, tobacco, motor and heating fuel) (B, TEDB situation on 1.7.2025)", "IE 5121 gap pass 2: Mineral oil tax with carbon charge, heating oil (rate from 1 May 2025) (B, change on 1.5.2025 (carbon charge on non-auto fuels))"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.year == 2025 && g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then
    ["2025 mineral oil tax: ordinary taxable petrol and propellant gas oil; supplied quantities are assumed to be litres at15C and dates to identify taxable release/import. Duty suspension, exports, biofuel and transport relief facts are not represented. Undated annual quantities are allocated280/365 before8October and85/365 from8October; this is a timing convention. Whole-EUR component rounding retained; cent settlement not represented."] else []) ++
  (if g.year == 2026 && g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then
    ["2026 mineral oil rate version unresolved: existing FA2026s2(3) July schedule conflicts with Revenue's October2026 current-rate publication and retained temporary cuts. Later enabling authority has not been read; later2026 rates are unverified."] else []) ++
  (if g.entity == .company && thresholdClass g != "" && !g.company.sales.isEmpty
      && !(priorTurnover g < 0 && (thresholdClass g == "eligibleGoods" || thresholdClass g == "services"))
      && !explicitReady g then
    ["5111 grade C: explicit threshold class needs valid date (from 6 March 2025 in 2025), statutory prior/current turnover, ordinary domestic supplies and effective election; current-year crossings need transaction timing"] else []) ++
  (if g.entity == .company && (thresholdClass g == "" || (priorTurnover g < 0 && (thresholdClass g == "eligibleGoods" || thresholdClass g == "services"))) then ["registration threshold from sales mix/class: €85,000 (>=90% goods) / €42,500 (services) per VATCA 2010 s. 2(1), s. 6(1)(c)-(d); prior-year turnover and election not specified"] else [])
  ++ (if g.consumption.any (fun s => s.good == .restaurants) then ["restaurant and catering at 13.5 % all 2025: the 9 % of s. 46 (1) (cb) ended 31.8.2023 and returns only from 1.7.2026 (Finance Act 2025 s. 71)"] else [])
  ++ (if g.year != 2025 && g.year != 2026 && g.consumption.any (fun s => [.petrol, .diesel, .cigarettes, .beer, .wine, .spirits].contains s.good) then ["excise (Finance Act 1999 Part 2 mineral oil tax, tobacco products tax, alcohol products tax) not read"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 IE: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 123 } == 23
#guard vat.embedded { good := .hotels, amount := 1135 } == 135
#guard vat.embedded { good := .electricity, amount := 109 } == 9
#guard vat.embedded { good := .food, amount := 100 } == 0
#guard vat.net { turnover := 42500, sales := [{ good := .other, net := 42500 }] } == 0
#guard vat.net { turnover := 85000, sales := [{ good := .other, net := 85000 }] } == 0
#guard vat.net { turnover := 85001, sales := [{ good := .other, net := 85001 }] } == 19550
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 911
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 112
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 424
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 1702
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 688
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 595
#guard gxDated0.dutyOn { good := .heatingOil, amount := 1700, quantity := 1000000 } {} == 199
#guard gxDated1.dutyOn { good := .heatingOil, amount := 1700, quantity := 1000000 } {} == 219
#guard gxDated0.windowDays 2025 + gxDated1.windowDays 2025 == 365
#guard cigaretteDue2025 { good := .cigarettes, amount := 100, quantity := 100000 } "2025-07-01" == 55
#guard cigaretteDue2025 { good := .cigarettes, amount := 100, quantity := 100000 } "2025-10-08" == 57
#guard cigaretteDue2025 { good := .cigarettes, amount := 400, quantity := 1000000 } "2025-10-08" == 533
#guard (alcoholRules2025.filter (·.appliesTo 2025 { good := .beer, amount := 300, quantity := 100000, abvBp := 120 } {})).map (·.duty 2025 { good := .beer, amount := 300, quantity := 100000, abvBp := 120 } {}) == [0]
#guard (alcoholRules2025.filter (·.appliesTo 2025 { good := .beer, amount := 300, quantity := 100000, abvBp := 250 } {})).map (·.duty 2025 { good := .beer, amount := 300, quantity := 100000, abvBp := 250 } {}) == [28]
#guard (alcoholRules2025.filter (·.appliesTo 2025 { good := .wine, amount := 800, quantity := 100000, abvBp := 500 } {})).map (·.duty 2025 { good := .wine, amount := 800, quantity := 100000, abvBp := 500 } {}) == [141]
#guard (alcoholRules2025.filter (·.appliesTo 2025 { good := .wine, amount := 800, quantity := 100000, abvBp := 1600 } {})).map (·.duty 2025 { good := .wine, amount := 800, quantity := 100000, abvBp := 1600 } {}) == [616]

end IeGlobal.Consumption

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/fa2024_act43_print.txt: "Fine-cut tobacco for the rolling of cigarettes …. …. …. …. Other smoking tobacco …. …. …. …. Rate of tax at— (a) except where paragraph (b) applies, €463.62 per thousand together with an amount eq", quoted; 463.62 EUR per thousand (plus 8.97 %), cigarettes): 100,000 sticks x 0.46362 = 46,362.00000
#guard (IeGlobal.Consumption.excise.rates[0]!).specific { good := .cigarettes, amount := 0, quantity := 100000000 } == 46362
-- B4 excise statute tests: end
