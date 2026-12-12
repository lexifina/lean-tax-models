import IlGlobal.Consumption
import TaxKernel.Global2.Dated

/-! # Israel 2026: purchase tax / בלו on petrol and diesel (5121; builder 6, research I il 6, grade B)

Customs and purchase tax book, items 2710121900 / 2710196900, as dated in the book (pages read 2026-11-22): petrol
3 604.33 (1.1) / 3 614.77 (1.5) / 3 656.52 (1.9) and the temporary cuts 3 232.79 (7.9) / 2 809.06 (5.10) / 3 232.79
(5.11-30.11.2026); diesel 3 453.33 / 3 463.33 / 3 503.33 ₪ per 1 000 l. Petrol after 30.11.2026 is not in the book
(listed grade C). Domestic בלו taken as equal (not read). -/

namespace IlGlobal.Y2026
open TaxKernel TaxKernel.Global

def fuelRules26 : List ExciseRule :=
  [{ good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 360433, perUnitDen := 100000, validFrom := "2026-01-01", validTo := "2026-05-01", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3604.33 ₪ per 1 000 l (2026-01-01 to 2026-05-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 361477, perUnitDen := 100000, validFrom := "2026-05-01", validTo := "2026-09-01", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3614.77 ₪ per 1 000 l (2026-05-01 to 2026-09-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 365652, perUnitDen := 100000, validFrom := "2026-09-01", validTo := "2026-09-07", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3656.52 ₪ per 1 000 l (2026-09-01 to 2026-09-07); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 323279, perUnitDen := 100000, validFrom := "2026-09-07", validTo := "2026-10-05", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3232.79 ₪ per 1 000 l (2026-09-07 to 2026-10-05); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 280906, perUnitDen := 100000, validFrom := "2026-10-05", validTo := "2026-11-05", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 2809.06 ₪ per 1 000 l (2026-10-05 to 2026-11-05); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .petrol, name := "מס קנייה / בלו על דלק (בנזין)", perUnitNum := 323279, perUnitDen := 100000, validFrom := "2026-11-05", validTo := "2026-12-01", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710121900/7, מס קניה 3232.79 ₪ per 1 000 l (2026-11-05 to 2026-12-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .diesel, name := "מס קנייה / בלו על דלק (סולר)", perUnitNum := 345333, perUnitDen := 100000, validFrom := "2026-01-01", validTo := "2026-05-01", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710196900/7, מס קניה 3453.33 ₪ per 1 000 l (2026-01-01 to 2026-05-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .diesel, name := "מס קנייה / בלו על דלק (סולר)", perUnitNum := 346333, perUnitDen := 100000, validFrom := "2026-05-01", validTo := "2026-09-01", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710196900/7, מס קניה 3463.33 ₪ per 1 000 l (2026-05-01 to 2026-09-01); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" },
   { good := .diesel, name := "מס קנייה / בלו על דלק (סולר)", perUnitNum := 350333, perUnitDen := 100000, validFrom := "2026-09-01", validTo := "", statute := "Purchase Tax Law 5712-1952; customs and purchase tax tariff item 2710196900/7, מס קניה 3503.33 ₪ per 1 000 l (2026-09-01 to open); shaarolami-query.customs.mof.gov.il ImportCustomsItemDetails (dated customs and purchase tax book; research y2026/c2025/il.json entry 6, pages in y2026/c2025/src/il); domestic בלו (Fuel Excise Law 5718-1958, צו הבלו על דלק not read) taken as equal" }]

-- lines without litres book no charge (listed as not computed)
def fuel26 : Family :=
  { exciseRuleFamily "מס קנייה / בלו על דלק" fuelRules26 with run := fun _ g _ => (exciseRuleCharges fuelRules26 g).filter (0 < ·.base) }

def fuelUnsupported26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => (s.good == .petrol || s.good == .diesel) && s.quantity <= 0) then
    ["מס קנייה / בלו על דלק: litres (quantity) of petrol or diesel not given; not computed"] else [])
  ++ (if g.consumption.any (·.good == .petrol) && !(eventDate g < "2026-12-01") then
    ["מס קנייה / בלו על דלק (בנזין): 1.12.2026 onwards not modelled (the temporary cut ends 30.11.2026; the later amount is not in the book) (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) then
    ["purchase tax on tobacco and alcohol: 2026 not modelled (grade C)"] else [])

-- 1 000 l in the 2026 periods; the last line: the same quantity on 1.1.2025 through the 2025 rules
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fuelRules26.filter (·.appliesTo 2026 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-01-01" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-01-01" }) == [3604]
#guard (fuelRules26.filter (·.appliesTo 2026 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-05-01" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-05-01" }) == [3614]
#guard (fuelRules26.filter (·.appliesTo 2026 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-09-06" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-09-06" }) == [3656]
#guard (fuelRules26.filter (·.appliesTo 2026 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-09-07" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-09-07" }) == [3232]
#guard (fuelRules26.filter (·.appliesTo 2026 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-10-05" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-10-05" }) == [2809]
#guard (fuelRules26.filter (·.appliesTo 2026 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-11-30" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-11-30" }) == [3232]
#guard (fuelRules26.filter (·.appliesTo 2026 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-12-01" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2026-12-01" }) == ([] : List Int)
#guard (fuelRules26.filter (·.appliesTo 2026 { good := .diesel, amount := 0, quantity := 1000000 } { date := "2026-04-30" })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } { date := "2026-04-30" }) == [3453]
#guard (fuelRules26.filter (·.appliesTo 2026 { good := .diesel, amount := 0, quantity := 1000000 } { date := "2026-09-01" })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } { date := "2026-09-01" }) == [3503]
#guard (IlGlobal.fuelRules25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 1000000 } { date := "2025-01-01" })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 1000000 } { date := "2025-01-01" }) == [3521]

end IlGlobal.Y2026
