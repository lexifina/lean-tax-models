import GhGlobal.Consumption
/-! Exact-value pins (ltm-o7c, 13 Dec 2026) for literals of the Ghana VAT path in
`GhGlobal/Consumption.lean` (2025 key; `ghBasketReady` requires year 2025).
Sources: GRA VAT page (fetched 13 Dec 2026; pre-reform build-up 1000 + 60 levies, VAT 159 per 1000 = 1,219),
VAT (Amendment) Act 2022 (Act 1087) s.1 (retail flat rate 3 %), Act 1107 (commercial property 5 %).
Not pinned: Y2026/Consumption:40 (750000): no text found (Act 1151 OCR copy s.6 carries no figure; the GRA page none). -/
namespace GhGlobal.Pins
open TaxKernel
open Lean

def ln (s : String) : Json := Json.mkObj [("sub", Json.str s)]
def fx (a : Int) : Json := Json.mkObj [("vatRetailerGoodsOnly", Json.bool true),
  ("vatRelevant12MonthSupplies", toJson a), ("vatNoCommissionerDirection", Json.bool true),
  ("vatStandardRateDirected", Json.bool false)]

-- provenance: statute (GRA VAT page; inclusive 123457*15/115 = 16103.08 -> 16103; exclusive 123457*159/1000 = 19629.66 -> 19629)
#guard ghDue .clothing (ln "ghImportedOrdinaryClothingDomesticSale") Json.null 123457 true = some 16103
#guard ghDue .clothing (ln "ghImportedOrdinaryClothingDomesticSale") Json.null 123457 false = some 19629
-- provenance: statute (Act 1107, 5 %: inclusive 123457*5/106 = 5823.4 -> 5823; exclusive 123457*5/100 = 6172.85 -> 6172)
#guard ghDue .rent (ln "ghBareCommercialPremisesLease") Json.null 123457 true = some 5823
#guard ghDue .rent (ln "ghBareCommercialPremisesLease") Json.null 123457 false = some 6172
-- provenance: statute (Act 1087 s.1, 3 %: 123457*3/104 = 3561.2 -> 3561; 123457*3/100 = 3703.7 -> 3703;
-- 359505*3/104 = 10370.3 -> 10370; 359506 inclusive: 35950600 > 345678*104 = 35950512 so outside the band -> none)
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 345678) 123457 true = some 3561
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 345678) 123457 false = some 3703
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 345678) 359506 true = none
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 345678) 359505 true = some 10370
-- provenance: statute (GRA VAT page, 1219 build-up: 731401*1000 = 731401000 > 600000*1219 = 731400000 -> none;
-- 731400*15/115 = 95400 exactly)
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 600000) 731401 true = none
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 600000) 731400 true = some 95400
-- provenance: statute (Act 1087 s.1 band GHS 200,000 - 500,000: value 10000 exclusive, inside 3 % = 300, outside 15.9 % = 1590)
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 200000) 10000 false = some 300
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 199999) 10000 false = some 1590
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 500000) 10000 false = some 300
#guard ghDue .other (ln "ghRetailOrdinaryGoods") (fx 500001) 10000 false = some 1590

end GhGlobal.Pins
