import TaxKernel.Global
import R5Common
import TaxKernel.Global2.ExciseRule

/-!
# Israel 2025: VAT (מס ערך מוסף, 5111); purchase tax and fuel excise not computed (5121)

Source: Value Added Tax Law 5736-1975, Hebrew Wikisource consolidation (verbatim but not the
official publisher: for every value):
* s. 2: VAT "בשיעור אחד ממחיר העסקה … כפי שקבע שר האוצר בצו"; the Wikisource note to s. 2 gives the order (VAT
  Order (Rate of Tax on a Transaction and on Import of Goods) 5765-2005 as amended): "שיעור המס על עסקה בישראל … יהיה
  18% ממחיר העסקה" (from 1 January 2025).
* s. 1 "עוסק פטור": turnover "אינו עולה על 120,000 שקלים חדשים לשנה (מתואם לשנת 2025)": no VAT below it.
* s. 31(1) exempt: residential leases up to 25 years ("השכרה למגורים"). s. 30(a)(13) zero rate: unprocessed fruit and
  vegetables of the kinds the Minister sets (not applied to the basket's `food`: flagged).
* s. 4: non-profit bodies and financial institutions pay wage (and profit) tax instead of VAT on their outputs: the
  basket's `financial` is exempt here; the wage tax is OECD 3000 (P4).
* Purchase Tax (Goods and Services) Law 5712-1952 and Fuel Excise Law 5718-1958:
  the amounts are set by orders not in these texts: not computed.
-/

namespace IlGlobal
open TaxKernel TaxKernel.Global R5Common

def vat : Vat :=
  { name := "מס ערך מוסף", standard := 1800, threshold := 120000,
    classOf := fun g => match g with
      | .rent | .financial => .exempt
      | _ => .standard }

def consumption : Family :=
  { name := "5111 מס ערך מוסף", covers := [.vat],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [vat.basketCharge g.consumption "VAT Law s. 2 and the 2005 rate order (18 %); s. 31(1); s. 4"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [vat.businessCharge g.company "VAT Law s. 1 (exempt dealer, 120,000 ₪ for 2025), s. 2"] else []) }

/-! ## 5121 purchase tax / בלו on petrol and diesel (2025 fix, il 6)

Dated per-1 000-litre amounts of the customs and purchase tax book (items 2710121900 petrol, 2710196900 diesel; periods
1.1 / 1.5 / 1.9.2025), charged on the basket's petrol and diesel litres (`quantity`). The book gives the purchase tax on
imported fuel; the domestic בלו (צו הבלו על דלק) mirrors it but was not read: taken as equal (flag). -/
def fuelRules25 : List ExciseRule :=
  [{ good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 352119, perUnitDen := 100000, validFrom := "2025-01-01", validTo := "2025-05-01", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3521.19 ₪ per 1 000 l (2025-01-01 to 2025-05-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research entry 6, pages); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 354866, perUnitDen := 100000, validFrom := "2025-05-01", validTo := "2025-09-01", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3548.66 ₪ per 1 000 l (2025-05-01 to 2025-09-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research entry 6, pages); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 360085, perUnitDen := 100000, validFrom := "2025-09-01", validTo := "", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3600.85 ₪ per 1 000 l (2025-09-01 to open); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research entry 6, pages); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .diesel, name := "מס קנייה / בלו על דלק (סולר)", perUnitNum := 337368, perUnitDen := 100000, validFrom := "2025-01-01", validTo := "2025-05-01", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710196900/7, מס קניה 3373.68 ₪ per 1 000 l (2025-01-01 to 2025-05-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research entry 6, pages); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .diesel, name := "מס קנייה / בלו על דלק (סולר)", perUnitNum := 340000, perUnitDen := 100000, validFrom := "2025-05-01", validTo := "2025-09-01", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710196900/7, מס קניה 3400.00 ₪ per 1 000 l (2025-05-01 to 2025-09-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research entry 6, pages); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .diesel, name := "מס קנייה / בלו על דלק (סולר)", perUnitNum := 345000, perUnitDen := 100000, validFrom := "2025-09-01", validTo := "", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710196900/7, מס קניה 3450.00 ₪ per 1 000 l (2025-09-01 to open); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research entry 6, pages); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" }]

-- lines without litres book no charge (listed as not computed)
def fuel : Family :=
  { exciseRuleFamily "מס קנייה / בלו על דלק" fuelRules25 with run := fun _ g _ => (exciseRuleCharges fuelRules25 g).filter (0 < ·.base) }

def fuelUnsupported (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => (s.good == .petrol || s.good == .diesel) && s.quantity <= 0) then
    ["מס קנייה / בלו על דלק: litres (quantity) of petrol or diesel not given; not computed"] else []

-- 1 000 l in each 2025 period (ExciseRule.perUnit rounds down to the shekel)
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2025-04-30" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2025-04-30" }) == [3521]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2025-05-01" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2025-05-01" }) == [3548]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2025-12-31" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2025-12-31" }) == [3600]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .diesel, amount := 0, quantity := 1000000 } { date := "2025-01-01" })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } { date := "2025-01-01" }) == [3373]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .diesel, amount := 0, quantity := 1000000 } { date := "2025-08-31" })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } { date := "2025-08-31" }) == [3400]
#guard (fuelRules25.filter (·.appliesTo 2025 { good := .diesel, amount := 0, quantity := 1000000 } { date := "2025-09-01" })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } { date := "2025-09-01" }) == [3450]

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if g.consumption.any (·.good == .food) then ["VAT: zero rate on unprocessed fruit and vegetables (s. 30(a)(13)) not applied to food"] else [])
  ++ (if g.consumption.any (fun s => s.good == .education || s.good == .health) then ["education and health from non-profit bodies bear no VAT (s. 4); taxed at 18 % here"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) then
    ["purchase tax on tobacco and alcohol: amounts in orders not read; not computed"] else [])
  ++ fuelUnsupported g

#guard vat.embedded { good := .food, amount := 11800 } == 1800
#guard vat.embedded { good := .rent, amount := 11800 } == 0
#guard vat.net { turnover := 120000, sales := [{ good := .other, net := 120000 }] } == 0

end IlGlobal
