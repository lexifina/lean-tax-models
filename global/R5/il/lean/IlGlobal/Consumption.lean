import TaxKernel.Global
import R5Common
import TaxKernel.Global2.ExciseRule
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Israel 2025: VAT (מס ערך מוסף, 5111); purchase tax and fuel excise not computed (5121)

Source: Value Added Tax Law 5736-1975, Hebrew Wikisource consolidation (`law/il_vat.txt`; verbatim but not the
official publisher: **grade B** for every value):
* s. 2: VAT "בשיעור אחד ממחיר העסקה … כפי שקבע שר האוצר בצו"; the Wikisource note to s. 2 gives the order (VAT
  Order (Rate of Tax on a Transaction and on Import of Goods) 5765-2005 as amended): "שיעור המס על עסקה בישראל … יהיה
  18% ממחיר העסקה" (from 1 January 2025).
* s. 1 "עוסק פטור": turnover "אינו עולה על 120,000 שקלים חדשים לשנה (מתואם לשנת 2025)": no VAT below it.
* s. 31(1) exempt: residential leases up to 25 years ("השכרה למגורים"). s. 30(a)(13) zero rate: unprocessed fruit and
  vegetables of the kinds the Minister sets (not applied to the basket's `food`: flagged).
* s. 4: non-profit bodies and financial institutions pay wage (and profit) tax instead of VAT on their outputs: the
  basket's `financial` is exempt here; the wage tax is OECD 3000 (P4).
* Purchase Tax (Goods and Services) Law 5712-1952 and Fuel Excise Law 5718-1958 (`law/il_pt.txt`, `law/il_fuel.txt`):
  the amounts are set by orders not in these texts: not computed.
-/

namespace IlGlobal
open TaxKernel TaxKernel.Global R5Common

def vat : Vat :=
  { name := "מס ערך מוסף", standard := 1800, threshold := 120000,
    classOf := fun g => match g with
      | .rent | .financial => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def consumptionLegacy : Family :=
  { name := "5111 מס ערך מוסף", covers := [.vat],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [vat.basketCharge g.consumption "VAT Law s. 2 and the 2005 rate order (18 %); s. 31(1); s. 4"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [vat.businessCharge g.company "VAT Law s. 1 (exempt dealer, 120,000 ₪ for 2025), s. 2"] else []) }

def ilDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def ilLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str line
  if date == "" then TaxKernel.K.«date».str g.raw else date

/-- VATLaw5736-1975s2 and adopted2024rateorder ss1-2:18percent from1Jan2025.
Official original law https://fs.knesset.gov.il/8/law/8_lsr_208901.pdf ;
exact order text in https://fs.knesset.gov.il/25/Committees/25_ptv_4206757.doc ;
full Knesset approval11March2024 vote3 in
https://fs.knesset.gov.il/25/Plenum/25_tor_4211059.doc .
Registered non-exempt dealer liability is established at the eventdate;
turnover alone cannot cancel that status. Threshold eligibility, exemptions,
inputcredits, exports and nonresident rules are not inferred here. -/
def ilDealerActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)).startsWith "il"

def ilDealerReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let raw := TaxKernel.K.«sales».arr co
  g.year == 2025 && ilDate (TaxKernel.K.«date».str g.raw)
  && TaxKernel.K.«vatRegime».str co == "ilRegistered2025"
  && TaxKernel.K.«vatDomesticResident».bool co false && TaxKernel.K.«vatLiabilityEstablished».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.zipIdx.all (fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    s.net >= 0 && !s.exported && ilDate (ilLineDate line g)
    && TaxKernel.K.«sub».str line == "ilOrdinaryDomestic"
    && [Good.other, .clothing, .books].contains s.good)

def consumption : Family :=
  { name := consumptionLegacy.name, covers := [.vat], run := fun es g rs =>
    let old := consumptionLegacy.run es g rs
    if g.entity != .company || !ilDealerActive g then old else
    old.filter (fun c => !c.isEvent .supplies) ++
    (if !ilDealerReady g || g.company.sales.isEmpty then [] else
      [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
        (fun _ => isum (g.company.sales.map (fun s => divR .down (s.net*1800) BP)))
        (eventTag := some .supplies) (bearer := .consumer)
        (statute := "VATLaw5736-1975s2;rateorder2005s1as2024amendments1-2,18percentfrom1Jan2025;explicitregisterednonexemptdealer https://fs.knesset.gov.il/25/Committees/25_ptv_4206757.doc ;fullKnessetapproval https://fs.knesset.gov.il/25/Plenum/25_tor_4211059.doc")]) }


/-! ## 5121 purchase tax / בלו on petrol and diesel (2025 fix, builder 6; research I il 6, grade B)

Dated per-1 000-litre amounts of the customs and purchase tax book (items 2710121900 petrol, 2710196900 diesel; periods
1.1 / 1.5 / 1.9.2025), charged on the basket's petrol and diesel litres (`quantity`). The book gives the purchase tax on
imported fuel; the domestic בלו (צו הבלו על דלק) mirrors it but was not read: taken as equal (flag, grade B). -/
def fuelRules25 : List ExciseRule :=
  [{ good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 352119, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 5 1), statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3521.19 ₪ per 1 000 l (2025-01-01 to 2025-05-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 354866, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 5 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 9 1), statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3548.66 ₪ per 1 000 l (2025-05-01 to 2025-09-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 360085, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 9 1), validTo := none, statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3600.85 ₪ per 1 000 l (2025-09-01 to open); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .diesel, name := "מס קנייה / בלו על דלק (סולר)", perUnitNum := 337368, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 5 1), statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710196900/7, מס קניה 3373.68 ₪ per 1 000 l (2025-01-01 to 2025-05-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .diesel, name := "מס קנייה / בלו על דלק (סולר)", perUnitNum := 340000, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 5 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 9 1), statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710196900/7, מס קניה 3400.00 ₪ per 1 000 l (2025-05-01 to 2025-09-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .diesel, name := "מס קנייה / בלו על דלק (סולר)", perUnitNum := 345000, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 9 1), validTo := none, statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710196900/7, מס קניה 3450.00 ₪ per 1 000 l (2025-09-01 to open); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" }]

-- lines without litres book no charge (listed as not computed)
def fuel : Family :=
  { exciseRuleFamily "מס קנייה / בלו על דלק" fuelRules25 with run := fun _ g _ => (exciseRuleCharges fuelRules25 g).filter (0 < ·.base) }

def fuelUnsupported (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => (s.good == .petrol || s.good == .diesel) && s.quantity <= 0) then
    ["מס קנייה / בלו על דלק: litres (quantity) of petrol or diesel not given; not computed"] else []

-- 1 000 l in each 2025 period (ExciseRule.perUnit rounds down to the shekel)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 4 30)) })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 4 30)) }) == [3521]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 5 1)) })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 5 1)) }) == [3548]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 12 31)) })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 12 31)) }) == [3600]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .diesel, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 1 1)) })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 1 1)) }) == [3373]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .diesel, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 8 31)) })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 8 31)) }) == [3400]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .diesel, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) }) == [3450]

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if g.entity == .company && ilDealerActive g && !g.company.sales.isEmpty && !ilDealerReady g then
    ["5111 grade C: explicit resident registered non-exempt2025dealer liability and dated ordinary domestic goods required; inputcredits/exports/exemptions/threshold eligibility unresolved"] else []) ++
  (if g.consumption.any (·.good == .food) then ["VAT: zero rate on unprocessed fruit and vegetables (s. 30(a)(13)) not applied to food"] else [])
  ++ (if g.consumption.any (fun s => s.good == .education || s.good == .health) then ["education and health from non-profit bodies bear no VAT (s. 4); taxed at 18 % here"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) then
    ["purchase tax on tobacco and alcohol: amounts in orders not read; not computed"] else [])
  ++ fuelUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .food, amount := 11800 } == 1800
#guard vat.embedded { good := .rent, amount := 11800 } == 0
#guard vat.net { turnover := 120000, sales := [{ good := .other, net := 120000 }] } == 0

end IlGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (IlGlobal.ilDate "2025-01-31") && !(IlGlobal.ilDate "2025-01-32")
#guard (IlGlobal.ilDate "2025-02-28") && !(IlGlobal.ilDate "2025-02-29")
#guard (IlGlobal.ilDate "2025-03-31") && !(IlGlobal.ilDate "2025-03-32")
#guard (IlGlobal.ilDate "2025-04-30") && !(IlGlobal.ilDate "2025-04-31")
#guard (IlGlobal.ilDate "2025-05-31") && !(IlGlobal.ilDate "2025-05-32")
#guard (IlGlobal.ilDate "2025-06-30") && !(IlGlobal.ilDate "2025-06-31")
#guard (IlGlobal.ilDate "2025-07-31") && !(IlGlobal.ilDate "2025-07-32")
#guard (IlGlobal.ilDate "2025-08-31") && !(IlGlobal.ilDate "2025-08-32")
#guard (IlGlobal.ilDate "2025-09-30") && !(IlGlobal.ilDate "2025-09-31")
#guard (IlGlobal.ilDate "2025-10-31") && !(IlGlobal.ilDate "2025-10-32")
#guard (IlGlobal.ilDate "2025-11-30") && !(IlGlobal.ilDate "2025-11-31")
#guard (IlGlobal.ilDate "2025-12-31") && !(IlGlobal.ilDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(IlGlobal.ilDate "2025-13-01") && !(IlGlobal.ilDate "2025-01-00")
-- B1 helper tests: end
