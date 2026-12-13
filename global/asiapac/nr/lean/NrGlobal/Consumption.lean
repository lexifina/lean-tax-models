import NrGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Nauru 2025: import excise (5121); no VAT or GST

Source: Customs Tariff Act 2014 Schedule 1 (Harmonized System Nomenclature of Nauru), RONLAW's current official reprint of
14 June 2024 (Sch 1 substituted by Act 3 of 2023 from 7 June 2023, amended by SL 1, 9 and 19 of 2024, the last from 14 June
2024), read in lexifina/nauru-law `acts/customs-tariff-act-2014/schedule/1.md` (retrieved October 2026: no later reprint,
so the 2025 text). The independently published import duty and import excise rates include:
* Chapter 1: 35 exact at 10 % import duty, import excise Free (Service 6, pp. 451,001–003, both years).
* Chapter 2: 87 exact at 10 % import duty, import excise Free (Service 6, pp. 451,004–008, both years). 0203.19.10, 0203.19.90 have no printed import rates.
* Chapter 3: 246 exact items at 10 % import duty on declared customs value; 244 are import excise Free.
  0308.90.10 and 0308.90.20 have import excise at the greater of 10 % or $30 per kg. 0304.99.90 has no
  printed import rate (Service 6, pp. 451,101–124, both years).
* Chapter 4: 36 exact at 10 %, 2 exact at 30 % import duty, import excise Free (Service 6, pp. 451,201–204, both years).
* Chapter 5: 18 exact at 10 %, heading 05.08 at 10 % import duty, import excise Free (Service 6, pp. 451,205–207, both years).
* Chapter 6: 16 exact at 10 % import duty, import excise Free (Service 6, pp. 451,208–209, both years).
* Chapter 7: 77 exact at 0 %, heading 07.07 at 0 % import duty, import excise Free (Service 6, pp. 451,401–405, both years).
* Chapter 8: 63 exact at 0 %, 8 exact at 10 % import duty, import excise Free (Service 6, pp. 451,406–409, both years).
* Chapter 9: 42 exact at 10 % import duty, import excise Free (Service 6, pp. 451,501–503, both years).
* Chapter 10: 26 exact at 10 % import duty, import excise Free (Service 6, pp. 451,504–505, both years).
* Chapter 11: 4 exact at 0 %, 24 exact at 10 % import duty, import excise Free (Service 6, pp. 451,506–508, both years).
* Chapter 12: 50 exact at 10 % import duty, import excise Free (Service 6, pp. 451,601–604, both years). Items 1211.90.10, 1211.90.20, 1211.90.30 use the higher of 15 % and the printed rate per kg.
* Chapter 13: 11 exact at 10 % import duty, import excise Free (Service 6, pp. 451,605–606, both years).
* Chapter 14: 6 exact at 10 % import duty, import excise Free (Service 6, pp. 451,607, both years).
* Chapter 15: 60 exact at 10 %, 1 exact at 30 %, heading 15.05 at 10 %, heading 15.18 at 10 % import duty, import excise Free (Service 6, pp. 451,608–613, both years).
* Chapter 16: 41 exact at 10 %, heading 16.01 at 10 % import duty, import excise Free (Service 6, pp. 451,701–703, both years).
* All 17 exact Chapter 17 items: 50 % of declared customs value, with 0 % ordinary import duty (Service 6,
  pp. 451,704–05, both years). Mixed food and goods outside Chapter 17 are not classified by this rule.
* Six rated Chapter 18 lines for cocoa beans, waste, paste, butter and unsweetened powder use 10 % of customs value;
  five exact 1806 lines use 50 %. All 11 lines have 0 % ordinary import duty (Service 6, p. 451,706, both years).
* Exact Chapter 19 items: 16 with 10 % ordinary import duty, two with 50 %, and three with 0 % ordinary duty and
  50 % import excise (Service 6, pp. 451,707–09, both years). Positive ad valorem duties use declared customs value.
* Exact Chapter 20 items: 43 with 10 % ordinary import duty, four with 50 %, six with $0.60 per litre and one with
  0 % duty. Only 2009.90.00 has import excise, the greater of $0.60 per litre and 50 % of declared customs value
  (Service 6, pp. 451,801–05, both years).
* Exact Chapter 21 items: 14 with 10 % ordinary import duty, two with 50 %, and three beverage preparations at
  $8.28, $9.24 and $12.12 per litre, respectively; all are excise-free (Service 6, pp. 451,806–08, both years).
* Chapter 23: 22 exact items and rated unsplit heading 2308 with 10 % ordinary duty on declared customs value;
  all 23 items are excise-free (Service 6, pp. 451,907–08, both years).
* Chapter 25: three exact salt lines with 30 % duty and 75 exact mineral lines with 10 % duty, including the four
  rated unsplit headings; all 78 are excise-free. Duties use declared customs value (Service 6, pp. 452,001–08, both years).
* Chapter 26: all 38 exact ore, slag and ash lines have 10 % duty on declared customs value and are excise-free
  (Service 6, pp. 452,101–03, both years).
* Chapter 27: 54 exact lines with 10 % import duty on declared customs value and no import excise; six exact
  light-oil lines have 0 % duty and separate import excise (Service 6, pp. 452,104–09, both years).
* Chapter 28: 179 exact lines with 10 % duty on declared customs value and no import excise
  (Service 6, pp. 452,203–15, both years).
* Chapter 29: 413 exact national items and unsplit 29.42 with 10 % duty on declared customs value and no
  import excise (Service 6, pp. 452,303–32, both years).
* Chapter 30: exact 3001.20/90.00 with 10 % duty and 43 exact lines with 0 % duty, all excise-free
  (Service 6, pp. 452,501–07, both years).
* Chapter 31: 24 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 452,509–11, both years).
* Chapter 32: 46 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 452,601–06, both years).
* Chapter 33: 34 exact lines at 10 % duty and 3302.90.13 at $12.12 per litre; all exact lines are excise-free.
  3302.90.12 import duty is unresolved (Service 6, pp. 452,607–09, both years).
* Chapter 34: 24 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 452,702–04, both years).
* Chapter 35: 15 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 452,705–06, both years).
* Chapter 36: 11 exact lines at 10 % duty; 3604.10.00 and 3604.90.00 print ministerial approval, not a duty rate.
  All 13 exact lines are excise-free (Service 6, pp. 452,801–02, both years).
* Chapter 37: 30 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 452,803–05, both years).
* Chapter 38: 129 exact lines at 10 % duty on declared customs value, excise-free. 3824.89.00 remains unresolved
  (Service 6, pp. 452,808–18, both years).
* Chapter 39: 157 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 452,904–13, both years).
* Chapter 40: 94 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,001–08, both years).
* Chapter 41: 37 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,009–13, both years).
* Chapter 42: 27 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,102–04, both years).
* Chapter 43: 12 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,105–106, both years).
* Chapter 44: 141 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,107–117, both years).
* Chapter 45: 8 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,118, both years).
* Chapter 46: 12 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,201–202, both years).
* Chapter 47: 21 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,203–204, both years).
* Chapter 48: 117 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,205–220, both years).
* Chapter 49: 23 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,301–304, both years).
* Chapter 50: 9 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,311, both years).
* Chapter 51: 38 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,401–403, both years).
* Chapter 52: 124 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,404–413, both years).
* Chapter 53: 23 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,414–415, both years).
* Chapter 54: 75 exact lines at 10 % duty on declared customs value and 2 at 0 %, excise-free (Service 6, pp. 453,501–505, both years).
* Chapter 55: 110 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,506–512, both years).
* Chapter 56: 31 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,601–604, both years).
* Chapter 57: 24 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,605–606, both years).
* Chapter 58: 41 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,607–610, both years).
* Chapter 59: 25 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,701–705, both years).
* Chapter 60: 44 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,706–708, both years).
* Chapter 61: 109 exact items and heading 61.06 at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,801–808, both years).
* Chapter 62: 122 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 453,901–908, both years).
* Chapter 63: 56 exact lines at 10 % duty on declared customs value and 4 at 0 %, excise-free (Service 6, pp. 454,001–004, both years).
* Chapter 64: 25 exact lines at 10 % duty on declared customs value and 6 at 0 %, excise-free (Service 6, pp. 454,005–008, both years).
* Chapter 65: 8 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,009, both years).
* Chapter 66: 6 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,101, both years).
* Chapter 67: 8 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,102–103, both years).
* Chapter 68: 53 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,104–110, both years).
* Chapter 69: 31 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,111–114, both years).
* Chapter 70: 76 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,201–208, both years).
* Chapter 71: 64 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,301–308, both years).
* Chapter 72: 184 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,401–415, both years).
* Chapter 73: 132 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,501–510, both years).
* Chapter 74: 49 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,601–606, both years).
* Chapter 75: 18 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,607–608, both years).
* Chapter 76: 39 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,609–612, both years).
* Chapter 78: 8 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,701–703, both years).
* Chapter 79: 10 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,704–706, both years).
* Chapter 80: 6 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,707–709, both years).
* Chapter 81: 56 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,710–713, both years).
* Chapter 82: 64 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,801–806, both years).
* Chapter 83: 39 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 454,807–810, both years).
* Chapter 84: 511 exact lines at 10 %, 68 at 25 % and four at 0 % import duty on declared customs value; six import-excise cells are blank and four separate items say Prohibit (Service 6, pp. 454,903–949, both years).
* Chapter 85: 308 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 455,201–229, both years).
* Chapter 86: 23 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 455,302–304, both years).
* Chapter 87: 179 exact lines at 0, 5, 10, 15, 20, 25, 30, 35 or 45 % import duty and Free import excise; 8703.90.10 has no rate (Service 6, pp. 455,305–317, both years).
* Chapter 88: 26 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 455,401–403, both years).
* Chapter 89: 22 exact lines at 15 % and two at 0 % import duty; import excise Free. 8902.00.00 has no printed rate; the two entries requiring Cabinet approval are not modelled (Service 6, pp. 455,404–406, both years).
* Chapter 90: 143 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 455,407–421, both years).
* Chapter 91: 49 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 455,601–604, both years).
* Chapter 92: 18 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 455,605–607, both years).
* Chapter 93: four exact lines with 0 % import duty; 18 lines say Cabinet Approval without a numeric import duty rate. Import excise Free on all 22 (Service 6, pp. 455,608–610, both years).
* Chapter 94: 56 exact lines at 10 % duty on declared customs value, excise-free (Service 6, pp. 455,701–705, both years).
* Chapter 95: 46 exact lines at 10 % duty on declared customs value and 5 at 0 %, excise-free (Service 6, pp. 455,706–710, both years).
* Chapter 96: 50 exact lines at 10 % duty on declared customs value and 1 at 0 %, excise-free (Service 6, pp. 455,801–806, both years).
* Chapter 97: 19 exact items and the explicitly rated heading 97.03 at 10 % duty on declared customs value, excise-free (Service 6, pp. 455,807–809, both years).
* Exact 2401.10/20/30.00 unmanufactured tobacco and 2402.10.00 cigars and similar goods containing tobacco:
  $390.40 per kg. Exact 2402.20.00 and 2402.90.00: $0.45 per stick. Ordinary import duty is 0 % for all six
  (Service 6, p. 451,909, both years); the no-HS cigarette estimate is unchanged.
* All ten exact 2403 items for other manufactured tobacco use $390.40 per kg of declared mass and 0 % ordinary
  import duty (Service 6, pp. 451,909–10, both years). A legally classified item is required.
* The 36 exact 2404 products use $18, $35, $55, $65, $75 or $85 per unit by national tariff item. Ordinary import
  duty is 0 % where printed; 2404.12.10 is left unread for ordinary duty (Service 6, pp. 451,910–14, both years).
* 2203.00.10-.30 malt beer: $4.80 a litre (3.5 % vol or less), $5.20 (over 3.5 % to 4.9 %), $5.90 (over 4.9 %).
  The legally classified item is required when HS 2203 is declared (Service 6, p. 451,902, both years);
* 2204.21.10-.30 wine in containers of 2 litres or less: $9.00 a litre (10 % or less), $9.50 (over 10 % to 13.5 %), $10.50
  (over 13.5 %). The same bands apply to 2204.22 (over 2 to 10 litres) and 2204.29 (other containers). Exact
  sparkling wine 2204.10.00 is $10.00 per litre; see Schedule 1 Chapter 22 Subheading Note 1;
* 2204.30.10/.20/.30 other grape must uses the same $9.00/$9.50/$10.50 per litre bands, by exact item.
  2201.10.00, 2201.90.00 and 2209.00.00 are excise-free with 0 % ordinary duty (Service 6, pp. 451,901/03/06, both years).
* 2205.10 flavoured fresh-grape wine in containers of 2 litres or less: $9.65, $10.88 and $11.75 per litre
  at 18 % or less, over 18 % to 20 %, and over 20 %, respectively. The same bands under 2205.90 are $10.00,
  $11.40 and $12.00 per litre. All six exact items have 0 % import duty (Service 6, pp. 451,903–04, both years);
* 2206.00.10 non-alcoholic beverages including ginger beer and the like: $0.65 a litre; 2206.00.20 (over 7 % to 14 %):
  $9.40 a litre; 2206.00.30 (over 14 %): $14.00 a litre. The three exact items have 0 % import duty (Service 6,
  p. 451,904, both years); there is no inferred rate for other alcoholic beverages at 7 % or less;
* 2207.10.00 undenatured ethyl alcohol at 80 % or higher and 2207.20.00 denatured ethyl alcohol or spirits of any
  strength: $28.00 a litre and 0 % import duty on both exact items (Service 6, p. 451,904, both years);
* Exact 2208 spirits items: product and strength determine the per-litre rate (Service 6, pp. 451,904–06, both years).
  All 27 read items have 0 % ordinary import duty; no rate is inferred from an unclassified spirits basket line;
* Exact light-oil items (RONLAW Service 6 print 23 November 2026, both years): 2710.12.10-.30 and .50-.60 $0.60 a litre;
  .40 white spirit 10 % of customs value; .70-.90 free of import excise.
The exact 2202.10.10 item has 10 % import excise on customs value; 2202.10.90 has the greater of $0.60 a litre
and 60 % of customs value. Both have 0 % ordinary duty. Exact 2202.91.00 and 2202.99.00 are excise-free and have
ordinary duty of $3.40 a litre (Service 6, pp. 451,901–02, both years). Unclassified sweetened beverages and sugar or
confectionery in mixed basket classes are not booked.
Legacy unclassified basket lines retain the import convention. Classified excise requires a declared import on taxable
items.

**Customs import duty (5123, kernel 2.8.0 `TariffRule`)**: the same Schedule's import duty column, for the headings read
(each checked uniform over its national lines): 1701 sugar 0 %; 2203 beer, 2204 wine, 2208 spirits,
2402 cigars and cigarettes 0 %; exact items 2710.12.10-.60 import duty 0 %, 2710.12.70-.90 import duty 10 %
(RONLAW Service 6 print of 23 November 2026, unchanged across model years); 6109 T-shirts, 6203 men's suits and trousers, the exact 8471 computer items listed above,
and the exact 8517 telephone items listed above at 10 %. No general rate for other goods (grade C); no preference declared (none read). Only lines given as
imported (`"imported"`, a foreign `"origin"`) pay; the customs value is the price before tax (Nauru has no VAT).
-/

namespace NrGlobal.Consumption
open TaxKernel TaxKernel.Global

def st (i : String) : String := "Customs Tariff Act 2014 Schedule 1 (reprint 14 June 2024) tariff item " ++ i ++ ", import excise"

/-- The import excise on one basket line ($); `none` when not booked. -/
def exciseOn (s : Spend) : Option (Int × String) :=
  match s.good with
  | .cigarettes => if s.quantity ≤ 0 then none else some (divR .down (s.quantity * 45) 100000, st "2402.20.00 ($0.45 per stick)")
  | .beer => if s.quantity ≤ 0 || s.abvBp ≤ 0 then none
      else if s.abvBp ≤ 350 then some (divR .down (s.quantity * 480) 100000, st "2203.00.10 ($4.80 a litre)")
      else if s.abvBp ≤ 490 then some (divR .down (s.quantity * 520) 100000, st "2203.00.20 ($5.20 a litre)")
      else some (divR .down (s.quantity * 590) 100000, st "2203.00.30 ($5.90 a litre)")
  | .wine => if s.quantity ≤ 0 || s.abvBp ≤ 0 then none
      else if s.abvBp ≤ 1000 then some (divR .down (s.quantity * 900) 100000, st "2204.21.10 ($9.00 a litre)")
      else if s.abvBp ≤ 1350 then some (divR .down (s.quantity * 950) 100000, st "2204.21.20 ($9.50 a litre)")
      else some (divR .down (s.quantity * 1050) 100000, st "2204.21.30 ($10.50 a litre)")
  | .petrol => if s.quantity ≤ 0 then none else some (divR .down (s.quantity * 60) 100000, st "2710.12.10 ($0.60 a litre)")
  | .diesel => if s.quantity ≤ 0 then none else some (divR .down (s.quantity * 60) 100000, st "2710.12.30 ($0.60 a litre)")
  | _ => none

def hasFuelCode (line : Spend) (facts : CustomsX) : Bool :=
  facts.hsRaw != TaxKernel.Global.HsIn.absent && (line.good == .petrol || line.good == .diesel || (facts.hsRaw.digits).startsWith "2710")

def fuelExcise (line : Spend) (extra : SpendX) (facts : CustomsX) (exempt : Bool) :
    Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  let code := (facts.hsRaw.code?).getD ""
  let perLitre := ["27101210", "27101220", "27101230", "27101250", "27101260"].contains code
  if ["27101270", "27101280", "27101290"].contains code then .ok none
  else if !perLitre && code != "27101240" then .error "exact supported fuel tariff item required"
  else if domestic then .error "import declaration and domestic origin require clarification"
  else if !extra.imported then .error "declare whether this is a chargeable import"
  else
    let item := "2710.12." ++ String.ofList (code.toList.drop 6)
    let basis := "Customs Tariff Act 2014 ss. 5-6, Schedule 1 tariff item " ++ item
    if perLitre then
      if line.quantity ≤ 0 then .error "fuel volume required"
      else .ok (some (line.amount, divR .down (line.quantity * 60) 100000, basis ++ " ($0.60 per litre)"))
    else if facts.customsValue < 0 then .error "fuel customs value required"
    else .ok (some (facts.customsValue, divR .down (facts.customsValue * 10) 100, basis ++ " (10 % of customs value)"))

def hasWineCode (line : Spend) (facts : CustomsX) : Bool :=
  let digits := facts.hsRaw.digits
  ["2204", "2205"].any (fun heading => digits.startsWith heading) ||
    (facts.hsRaw != TaxKernel.Global.HsIn.absent && line.good == .wine && !hasFuelCode line facts)

def classifiedVolumeHeading (line : Spend) (facts : CustomsX) : Option String :=
  let digits := facts.hsRaw.digits
  if line.good == .spirits && (facts.hsRaw == TaxKernel.Global.HsIn.absent || digits == "22") then some "2208"
  else ["2203", "2206", "2207", "2208"].find? (fun heading => digits.startsWith heading)

def volumeItem (code : String) : String :=
  String.ofList (code.toList.take 4) ++ "." ++ String.ofList (code.toList.drop 4 |>.take 2) ++ "." ++ String.ofList (code.toList.drop 6)

def isNonAlcoholicHeading (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "2202"

def isPlainLiquidHeading (facts : CustomsX) : Bool :=
  ["2201", "2209"].any (fun heading => (facts.hsRaw.digits).startsWith heading)

def plainLiquidItems : List String := ["22011000", "22019000", "22090000"]

def exactPlainLiquid (facts : CustomsX) : Bool := plainLiquidItems.contains ((facts.hsRaw.code?).getD "")

def plainLiquidExcise (extra : SpendX) (facts : CustomsX) (exempt : Bool) : Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) || exactPlainLiquid facts then .ok none
  else .error "exact supported 2201 or 2209 tariff item required"

def isSugarChapter (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "17"

def isCocoaChapter (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "18"

def cocoaItems : List (String × Int) :=
  [("1801", 10), ("1802", 10), ("18031000", 10), ("18032000", 10), ("18040000", 10), ("18050000", 10),
   ("18061000", 50), ("18062000", 50), ("18063100", 50), ("18063200", 50), ("18069000", 50)]

def cocoaCode (raw : String) : String :=
  let code := (hsNormalize raw).getD ""
  if ["180100", "18010000"].contains code then "1801"
  else if ["180200", "18020000"].contains code then "1802" else code

def cocoaItem (code : String) : String := if code.length == 4 then code else volumeItem code

def cocoaExcise (extra : SpendX) (facts : CustomsX) (exempt : Bool) : Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  let code := cocoaCode facts.hsRaw.text
  match cocoaItems.find? (fun item => item.1 == code) with
  | none => .error "exact supported Chapter 18 tariff item required"
  | some (_, rate) =>
    if domestic then .error "import declaration and domestic origin require clarification"
    else if !extra.imported then .error "declare whether this is a chargeable import"
    else if facts.customsValue < 0 then .error "Chapter 18 customs value required"
    else
      let citation := "Customs Tariff Act 2014 ss. 5-6, Schedule 1 tariff item " ++ cocoaItem code ++
        s!" ({rate} % of customs value)"
      .ok (some (facts.customsValue, divR .down (facts.customsValue * rate) 100, citation))

def sugarItems : List String :=
  ["17011200", "17011300", "17011400", "17019100", "17019900", "17021100", "17021900", "17022000",
   "17023000", "17024000", "17025000", "17026000", "17029000", "17031000", "17039000", "17041000", "17049000"]

def sugarExcise (extra : SpendX) (facts : CustomsX) (exempt : Bool) : Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  let code := (facts.hsRaw.code?).getD ""
  if !sugarItems.contains code then .error "exact supported Chapter 17 tariff item required"
  else if domestic then .error "import declaration and domestic origin require clarification"
  else if !extra.imported then .error "declare whether this is a chargeable import"
  else if facts.customsValue < 0 then .error "Chapter 17 customs value required"
  else
    let citation := "Customs Tariff Act 2014 ss. 5-6, Schedule 1 tariff item " ++ volumeItem code ++ " (50 % of customs value)"
    .ok (some (facts.customsValue, divR .down (facts.customsValue * 50) 100, citation))

def isCerealChapter (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "19"

def isProduceChapter (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "20"

def isPreparedFoodChapter (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "21"

def isFodderChapter (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "23"

def fodderItems : List String :=
  ["23011000", "23012000", "23021000", "23023000", "23024000", "23025000", "23031000", "23032000",
   "23033000", "23040000", "23050000", "23061000", "23062000", "23063000", "23064100", "23064900",
   "23065000", "23066000", "23069000", "23070000", "2308", "23091000", "23099000"]

def fodderCode (raw : String) : String :=
  let code := (hsNormalize raw).getD ""
  if ["230800", "23080000"].contains code then "2308" else code

def fodderExcise (extra : SpendX) (facts : CustomsX) (exempt : Bool) : Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) || fodderItems.contains (fodderCode facts.hsRaw.text) then .ok none
  else .error "exact supported Chapter 23 tariff item required"

def tariffChapter (facts : CustomsX) : String := String.ofList ((facts.hsRaw.digits).toList.take 2)

def isValueTariffChapter (facts : CustomsX) : Bool :=
  ["01", "02", "03", "04", "05", "06", "07", "08", "09", "10", "11", "12", "13", "14", "15", "16", "25", "26", "28", "29", "30", "31", "32", "33", "34", "35", "36", "37", "38", "39", "40", "41", "42", "43", "44", "45", "46", "47", "48", "49", "50", "51", "52", "53", "54", "55", "56", "57", "58", "59", "60", "61", "62", "63", "64", "65", "66", "67", "68", "69", "70", "71", "72", "73", "74", "75", "76", "78", "79", "80", "81", "82", "83", "84", "85", "86", "87", "88", "89", "90", "91", "92", "93", "94", "95", "96", "97"].contains (tariffChapter facts)

def perfumeryVolumeItem : String := "33029013"

def perfumeryUnresolvedItem : String := "33029012"

def approvalTariffItems : List String := ["36041000", "36049000"]

def miscChemicalUnresolvedItem : String := "38248900"

def valueTariffHeadings : List String := ["2502", "2503", "2507", "2512", "2942"]

@[noinline] def machineryValueTariffItems : List (String × Int) :=
  (["84021100", "84021200", "84021900", "84022000", "84029000", "84031000", "84039000", "84041000",
    "84042000", "84049000", "84051000", "84059000", "84061000", "84068100", "84068200", "84069000",
    "84071000", "84073100", "84073200", "84073300", "84073400", "84079000", "84081000", "84082000",
    "84089000", "84091000", "84099110", "84099190", "84099910", "84099990", "84101100", "84101200",
    "84101300", "84109000", "84111100", "84111200", "84112100", "84112200", "84118100", "84118200",
    "84119100", "84119900", "84121000", "84122100", "84122900", "84123100", "84123900", "84128000",
    "84129000", "84131100", "84131900", "84132000", "84133000", "84134000", "84135000", "84136000",
    "84137000", "84138100", "84138200", "84139100", "84139200", "84141000", "84142000", "84143000",
    "84144000", "84145100", "84145900", "84146000", "84147000", "84148000", "84149000", "84151000",
    "84152000", "84158100", "84158200", "84158300", "84159000", "84161000", "84162000", "84163000",
    "84169000", "84171000", "84172000", "84178000", "84179000", "84181010", "84181090", "84182110",
    "84182190", "84182910", "84182990", "84183000", "84184000", "84185010", "84185090", "84186100",
    "84186910", "84186990", "84189100", "84189900", "84191100", "84191200", "84191900", "84192000",
    "84193300", "84193400", "84193500", "84193900", "84194000", "84195000", "84196000", "84198100",
    "84198900", "84199000", "84201000", "84209100", "84209900", "84211100", "84211200", "84211910",
    "84211920", "84211990", "84212110", "84212190", "84212210", "84212290", "84212310", "84212390",
    "84212910", "84212990", "84213100", "84213200", "84213900", "84219110", "84219190", "84219910",
    "84219990", "84221100", "84221900", "84222000", "84223000", "84224000", "84229000", "84231000",
    "84232000", "84233000", "84238100", "84238200", "84238910", "84238990", "84239000", "84241000",
    "84242000", "84243000", "84244100", "84244900", "84248200", "84248900", "84249000", "84251100",
    "84251900", "84253100", "84253900", "84254100", "84254200", "84254900", "84311000", "84312000",
    "84313100", "84313900", "84314100", "84314200", "84314300", "84314900", "84321000", "84322100",
    "84322900", "84323100", "84323900", "84324100", "84324200", "84328000", "84329000", "84331100",
    "84331910", "84331919", "84332000", "84333000", "84334000", "84335100", "84335200", "84335300",
    "84335900", "84336000", "84339000", "84341000", "84342000", "84349000", "84351000", "84359000",
    "84361000", "84362100", "84362900", "84368000", "84369100", "84369900", "84371000", "84378000",
    "84379000", "84381000", "84382000", "84383000", "84384000", "84385000", "84386000", "84388000",
    "84389000", "84391000", "84392000", "84393000", "84399100", "84399900", "84401000", "84409000",
    "84411000", "84412000", "84413000", "84414000", "84418000", "84419000", "84423000", "84424000",
    "84425000", "84431100", "84431200", "84431300", "84431400", "84431500", "84431600", "84431700",
    "84431900", "84433100", "84433200", "84433900", "84439100", "84439900", "84440000", "84451100",
    "84451200", "84451300", "84451900", "84452000", "84453000", "84454000", "84459000", "84461000",
    "84462100", "84462900", "84463000", "84471100", "84471200", "84472000", "84479000", "84481100",
    "84481900", "84482000", "84483100", "84483200", "84483300", "84483900", "84484200", "84484900",
    "84485100", "84485900", "84490000", "84501100", "84501200", "84501900", "84502000", "84509000",
    "84511000", "84512100", "84512900", "84513000", "84514000", "84515000", "84518000", "84519000",
    "84521000", "84522100", "84522900", "84523000", "84529000", "84531000", "84532000", "84538000",
    "84539000", "84541000", "84542000", "84543000", "84549000", "84551000", "84552100", "84552200",
    "84553000", "84559000", "84561100", "84561200", "84562000", "84563000", "84564000", "84565000",
    "84569000", "84571000", "84572000", "84573000", "84581100", "84581900", "84589100", "84589900",
    "84591000", "84592100", "84592900", "84593100", "84593900", "84594100", "84594900", "84595100",
    "84595900", "84596100", "84596900", "84597000", "84601200", "84601900", "84602200", "84602300",
    "84602400", "84602900", "84603100", "84603900", "84604000", "84609000", "84612000", "84613000",
    "84614000", "84615000", "84619000", "84621100", "84621900", "84622200", "84622300", "84622400",
    "84622500", "84622600", "84622900", "84623200", "84623300", "84623900", "84624200", "84624900",
    "84625100", "84625900", "84626100", "84626200", "84626300", "84626900", "84629000", "84631000",
    "84632000", "84633000", "84639000", "84641000", "84642000", "84649000", "84651000", "84652000",
    "84659100", "84659200", "84659300", "84659400", "84659500", "84659600", "84659900", "84661000",
    "84662000", "84663000", "84669100", "84669200", "84669300", "84669400", "84671100", "84671900",
    "84672100", "84672200", "84672900", "84678100", "84678900", "84679100", "84679200", "84679900",
    "84681000", "84682000", "84688000", "84689000", "84701000", "84702100", "84702900", "84703000",
    "84705000", "84709000", "84713000", "84714100", "84714900", "84715000", "84716000", "84717000",
    "84718000", "84719000", "84721000", "84723000", "84729000", "84732100", "84732900", "84733000",
    "84734000", "84735000", "84741000", "84742000", "84743100", "84743200", "84743900", "84748000",
    "84749000", "84751000", "84752100", "84752900", "84759000", "84762100", "84762900", "84768100",
    "84768900", "84769000", "84771000", "84772000", "84773000", "84774000", "84775100", "84775900",
    "84778000", "84779000", "84781000", "84789000", "84791000", "84792000", "84793000", "84794000",
    "84795000", "84796000", "84797100", "84797900", "84798100", "84798200", "84798300", "84798900",
    "84799000", "84801000", "84802000", "84803000", "84804100", "84804900", "84805000", "84806000",
    "84807100", "84807900", "84811000", "84812000", "84813000", "84814000", "84818000", "84819000",
    "84821000", "84822000", "84823000", "84824000", "84825000", "84828000", "84829100", "84829900",
    "84831000", "84832000", "84833000", "84834000", "84835000", "84836000", "84839000", "84841000",
    "84842000", "84849000", "84851000", "84852000", "84853000", "84858000", "84859000", "84861000",
    "84862000", "84863000", "84864010", "84864090", "84869000", "84871000", "84879000",
    "85011000", "85012000", "85013100", "85013200", "85013300", "85013400", "85014000", "85015100",
    "85015200", "85015300", "85016100", "85016200", "85016300", "85016400", "85017100", "85017200",
    "85018000", "85021100", "85021200", "85021300", "85022000", "85023100", "85023900", "85024000",
    "85030000", "85041000", "85042100", "85042200", "85042300", "85043100", "85043200", "85043300",
    "85043400", "85044000", "85045000", "85049000", "85051100", "85051900", "85052000", "85059000",
    "85061000", "85063000", "85064000", "85065000", "85066000", "85068000", "85069000", "85071000",
    "85072000", "85073000", "85075000", "85076000", "85078000", "85079000", "85081100", "85081910",
    "85081990", "85086000", "85087010", "85087090", "85094000", "85098000", "85099000", "85101000",
    "85102000", "85103000", "85109000", "85111000", "85112000", "85113000", "85114000", "85115000",
    "85118000", "85119000", "85121000", "85122000", "85123000", "85124000", "85129000", "85131000",
    "85139000", "85141100", "85141900", "85142000", "85143100", "85143200", "85143900", "85144000",
    "85149000", "85151100", "85151900", "85152100", "85152900", "85153100", "85153900", "85158000",
    "85159000", "85161000", "85162100", "85162900", "85163100", "85163200", "85163300", "85164000",
    "85165000", "85166000", "85167100", "85167200", "85167900", "85168000", "85169000", "85171100",
    "85171300", "85171400", "85171800", "85176100", "85176210", "85176290", "85176900", "85177100",
    "85177900", "85181000", "85182100", "85182200", "85182900", "85183000", "85184000", "85185000",
    "85189000", "85192000", "85193000", "85198100", "85198900", "85211000", "85219000", "85221010",
    "85221090", "85229010", "85229090", "85232100", "85232900", "85234100", "85234900", "85235100",
    "85235200", "85235900", "85238000", "85241100", "85241200", "85241900", "85249100", "85249200",
    "85249900", "85255000", "85256000", "85258100", "85258200", "85258300", "85258900", "85261000",
    "85269100", "85269200", "85271200", "85271300", "85271910", "85271990", "85272100", "85272910",
    "85272990", "85279100", "85279200", "85279910", "85279990", "85284200", "85284900", "85285200",
    "85285900", "85286200", "85286900", "85287100", "85287200", "85287300", "85291000", "85299010",
    "85299020", "85299030", "85301000", "85308000", "85309000", "85311000", "85312000", "85318000",
    "85319000", "85321000", "85322100", "85322200", "85322300", "85322400", "85322500", "85322900",
    "85323000", "85329000", "85331000", "85332100", "85332900", "85333100", "85333900", "85334000",
    "85339000", "85340000", "85351000", "85352100", "85352900", "85353000", "85354000", "85359000",
    "85361000", "85362000", "85363000", "85364100", "85364900", "85365000", "85366100", "85366900",
    "85367000", "85369000", "85371000", "85372000", "85381000", "85389000", "85391010", "85391090",
    "85392100", "85392200", "85392900", "85393100", "85393200", "85393900", "85394100", "85394900",
    "85395100", "85395200", "85399000", "85401100", "85401200", "85402000", "85404000", "85406000",
    "85407100", "85407900", "85408100", "85408900", "85409100", "85409900", "85411000", "85412100",
    "85412900", "85413000", "85414100", "85414200", "85414300", "85414900", "85415100", "85415900",
    "85416000", "85419000", "85423100", "85423200", "85423300", "85423900", "85429000", "85431000",
    "85432000", "85433000", "85434000", "85437000", "85439000", "85441100", "85441900", "85442000",
    "85443010", "85443090", "85444200", "85444900", "85446000", "85447000", "85451100", "85451900",
    "85452000", "85459000", "85461000", "85462000", "85469000", "85471000", "85472000", "85479000",
    "85480000", "85491100", "85491200", "85491300", "85491400", "85491900", "85492100", "85492900",
    "85493100", "85493900", "85499100", "85499900",
    "86011000", "86012000", "86021000", "86029000", "86031000", "86039000", "86040000", "86050000",
    "86061000", "86063000", "86069100", "86069200", "86069900", "86071100", "86071200", "86071900",
    "86072100", "86072900", "86073000", "86079100", "86079900", "86080000", "86090000"]).map (fun code => (code, 10)) ++
  (["84261110", "84261120", "84261210", "84261220", "84261910", "84261920", "84262010", "84262020",
    "84263010", "84263020", "84264110", "84264120", "84264910", "84264920", "84269110", "84269120",
    "84269910", "84269920", "84271010", "84271020", "84272010", "84272020", "84279010", "84279020",
    "84281000", "84282000", "84283100", "84283200", "84283300", "84283900", "84284000", "84286000",
    "84287000", "84289000", "84291110", "84291120", "84291910", "84291920", "84292010", "84292020",
    "84293010", "84293020", "84294010", "84294020", "84295110", "84295120", "84295210", "84295220",
    "84295910", "84295920", "84301010", "84301020", "84302010", "84302020", "84303110", "84303120",
    "84303910", "84303920", "84304110", "84304120", "84304910", "84304920", "84305010", "84305020",
    "84306110", "84306120", "84306910", "84306920"]).map (fun code => (code, 25)) ++
  (["84072110", "84072120", "84072910", "84072920"]).map (fun code => (code, 0))

@[noinline] def transportValueTariffItems : List (String × Int) :=
  (["87120000"]).map (fun code => (code, 0)) ++
  (["87021020", "87022020", "87023020", "87032120", "87032220", "87032320", "87032420", "87033120",
    "87033220", "87033320", "87034020", "87035020", "87036020", "87037020", "87038020", "87039020"]).map (fun code => (code, 5)) ++
  (["87071000", "87079000", "87081000", "87082100", "87082200", "87082900", "87083000", "87084000",
    "87085000", "87087000", "87088000", "87089100", "87089200", "87089300", "87089400", "87089500",
    "87089900", "87099000", "87111010", "87111020", "87112011", "87112012", "87131000", "87139000",
    "87141010", "87141090", "87142000", "87149100", "87149200", "87149300", "87149400", "87149500",
    "87149600", "87149900", "87150000", "87161000", "87162000", "87163100", "87163900", "87164000",
    "87168000", "87169000",
    "88010000", "88021100", "88021200", "88022000", "88023000", "88024000", "88026000", "88040000",
    "88051000", "88052100", "88052900", "88061000", "88062100", "88062200", "88062300", "88062400",
    "88062900", "88069100", "88069200", "88069300", "88069400", "88069900", "88071000", "88072000",
    "88073000", "88079000"]).map (fun code => (code, 10)) ++
  (["87011010", "87011020"]).map (fun code => (code, 15)) ++
  (["87021011", "87021013", "87022011", "87022013", "87023011", "87023013", "87024011", "87024013",
    "87029011", "87029013", "87032111", "87032211", "87032311", "87032411", "87033111", "87033211",
    "87033311", "87034011", "87035011", "87036011", "87037011", "87038011", "87039011"]).map (fun code => (code, 20)) ++
  (["87012100", "87012200", "87012300", "87012400", "87012900", "87013010", "87013020", "87019111",
    "87019112", "87019191", "87019192", "87019211", "87019212", "87019291", "87019292", "87019311",
    "87019312", "87019391", "87019392", "87019411", "87019412", "87019491", "87019492", "87019511",
    "87019512", "87019591", "87019592", "87041000", "87043110", "87043120", "87045110", "87045120",
    "87046010", "87046020", "87052000", "87060000", "87091100", "87091900", "87113010", "87113020",
    "87114010", "87114020", "87115010", "87115020", "87116010", "87116020", "87119010", "87119020"]).map (fun code => (code, 25)) ++
  (["87021012", "87021014", "87022012", "87022014", "87023012", "87023014", "87024012", "87024014",
    "87029012", "87029019", "87031000", "87032112", "87032212", "87032312", "87032412", "87033112",
    "87033212", "87033312", "87034012", "87035012", "87036012", "87037012", "87038012", "87039012"]).map (fun code => (code, 30)) ++
  (["87042110", "87042120", "87042210", "87042220", "87043210", "87043220", "87044110", "87044120",
    "87044210", "87044220", "87045210", "87045220", "87051000", "87053000", "87054000", "87059000"]).map (fun code => (code, 35)) ++
  (["87042310", "87042320", "87044310", "87044320", "87049010", "87049020", "87100000"]).map (fun code => (code, 45))

@[noinline] def vesselValueTariffItems : List (String × Int) :=
  (["89039910", "89039920"]).map (fun code => (code, 0)) ++
  (["89011000", "89012000", "89013000", "89019000", "89031100", "89031200", "89031900", "89032100",
    "89032200", "89032300", "89033100", "89033200", "89033300", "89039300", "89039990", "89040000",
    "89051000", "89052000", "89059000", "89071000", "89079000", "89080000"]).map (fun code => (code, 15))

@[noinline] def instrumentValueTariffItems : List (String × Int) :=
  ([
    "90011000", "90012000", "90013000", "90014000", "90015000", "90019000", "90021100", "90021900",
    "90022000", "90029000", "90031100", "90031900", "90039000", "90041000", "90049000", "90051000",
    "90058000", "90059000", "90063000", "90064000", "90065300", "90065900", "90066100", "90066900",
    "90069100", "90069900", "90071000", "90072000", "90079100", "90079200", "90085000", "90089000",
    "90101000", "90105000", "90106000", "90109000", "90111000", "90112000", "90118000", "90119000",
    "90121000", "90129000", "90131000", "90132000", "90138000", "90139000", "90141000", "90142000",
    "90148000", "90149000", "90151000", "90152000", "90153000", "90154000", "90158000", "90159000",
    "90160000", "90171000", "90172000", "90173000", "90178000", "90179000", "90181100", "90181200",
    "90181300", "90181400", "90181900", "90182000", "90183100", "90183200", "90183900", "90184100",
    "90184900", "90185000", "90189000", "90191000", "90192000", "90200000", "90211000", "90212100",
    "90212900", "90213100", "90213900", "90214000", "90215000", "90219000", "90221200", "90221300",
    "90221400", "90221900", "90222100", "90222900", "90223000", "90229000", "90230000", "90241000",
    "90248000", "90249000", "90251100", "90251900", "90258000", "90259000", "90261000", "90262000",
    "90268000", "90269000", "90271000", "90272000", "90273000", "90275000", "90278100", "90278900",
    "90279000", "90281000", "90282000", "90283000", "90289000", "90291000", "90292000", "90299000",
    "90301000", "90302000", "90303100", "90303200", "90303300", "90303900", "90304000", "90308200",
    "90308400", "90308900", "90309000", "90311000", "90312000", "90314100", "90314900", "90318000",
    "90319000", "90321000", "90322000", "90328100", "90328900", "90329000", "90330000",
    "91011100", "91011900", "91012100", "91012900", "91019100", "91019900", "91021100", "91021200",
    "91021900", "91022100", "91022900", "91029100", "91029900", "91031000", "91039000", "91040000",
    "91051100", "91051900", "91052100", "91052900", "91059100", "91059900", "91061000", "91069000",
    "91070000", "91081100", "91081200", "91081900", "91082000", "91089000", "91091000", "91099000",
    "91101100", "91101200", "91101900", "91109000", "91111000", "91112000", "91118000", "91119000",
    "91122000", "91129000", "91131000", "91132000", "91139010", "91139090", "91143000", "91144000",
    "91149000",
    "92011000", "92012000", "92019000", "92021000", "92029010", "92029090", "92051000", "92059000",
    "92060000", "92071000", "92079000", "92081000", "92089000", "92093000", "92099100", "92099200",
    "92099400", "92099900",
    "94011000", "94012000", "94013100", "94013900", "94014100", "94014900", "94015200", "94015300",
    "94015900", "94016100", "94016900", "94017100", "94017900", "94018000", "94019100", "94019900",
    "94021010", "94021020", "94021090", "94029000", "94031000", "94032000", "94033000", "94034000",
    "94035000", "94036000", "94037000", "94038200", "94038300", "94038900", "94039100", "94039900",
    "94041000", "94042100", "94042900", "94043000", "94044000", "94049000", "94051100", "94051900",
    "94052100", "94052900", "94053100", "94053900", "94054100", "94054200", "94054900", "94055000",
    "94056100", "94056900", "94059100", "94059200", "94059900", "94061000", "94062000", "94069000",
    "95030010", "95030020", "95030030", "95030090", "95042000", "95043010", "95043090", "95044000",
    "95045000", "95049010", "95049020", "95049030", "95049090", "95051000", "95059000", "95061100",
    "95061200", "95061900", "95062100", "95062900", "95063100", "95063200", "95063900", "95064000",
    "95065100", "95065900", "95066100", "95066200", "95066900", "95067000", "95069100", "95069910",
    "95069920", "95069930", "95069940", "95069990", "95081000", "95082100", "95082200", "95082300",
    "95082400", "95082500", "95082600", "95082900", "95083000", "95084000",
    "96011000", "96019010", "96019020", "96019090", "96020000", "96031000", "96032100", "96032900",
    "96033000", "96034000", "96035000", "96039000", "96040000", "96050000", "96061000", "96062100",
    "96062200", "96062900", "96063000", "96071100", "96071900", "96072000", "96081000", "96082000",
    "96083000", "96084000", "96085000", "96086000", "96089100", "96089900", "96091000", "96092000",
    "96099000", "96100000", "96110000", "96121000", "96122000", "96131000", "96132000", "96138000",
    "96139000", "96140000", "96151100", "96151900", "96159000", "96161000", "96162000", "96170000",
    "96180000", "96200000", "9703",
    "97012100", "97012200", "97012900", "97019100", "97019200", "97019900", "97021000", "97029000",
    "97031000", "97039000", "97040000", "97051000", "97052100", "97052200", "97052900", "97053100",
    "97053900", "97061000", "97069000"]).map (fun code => (code, 10))

@[noinline] def aquaticValueTariffItems : List (String × Int) :=
  (["03011100", "03011900", "03019100", "03019200", "03019300", "03019400", "03019500", "03019910",
    "03019920", "03019930", "03019990", "03021100", "03021300", "03021400", "03021900", "03022100",
    "03022200", "03022300", "03022400", "03022900", "03023100", "03023200", "03023300", "03023400",
    "03023500", "03023600", "03023900", "03024100", "03024200", "03024300", "03024400", "03024500",
    "03024600", "03024700", "03024910", "03024920", "03024990", "03025100", "03025200", "03025300",
    "03025400", "03025500", "03025600", "03025900", "03027100", "03027200", "03027300", "03027400",
    "03027900", "03028100", "03028200", "03028300", "03028400", "03028500", "03028910", "03028920",
    "03028930", "03028990", "03029100", "03029200", "03029900", "03031100", "03031200", "03031300",
    "03031400", "03031900", "03032300", "03032400", "03032500", "03032600", "03032900", "03033100",
    "03033200", "03033300", "03033400", "03033900", "03034100", "03034200", "03034300", "03034400",
    "03034500", "03034600", "03034900", "03035100", "03035300", "03035400", "03035500", "03035600",
    "03035700", "03035900", "03036300", "03036400", "03036500", "03036600", "03036700", "03036800",
    "03036900", "03038100", "03038200", "03038300", "03038400", "03038900", "03039100", "03039200",
    "03039900", "03043100", "03043200", "03043300", "03043900", "03044100", "03044200", "03044300",
    "03044400", "03044500", "03044600", "03044700", "03044800", "03044900", "03045100", "03045200",
    "03045300", "03045400", "03045500", "03045600", "03045700", "03045900", "03046100", "03046200",
    "03046300", "03046900", "03047100", "03047200", "03047300", "03047400", "03047500", "03047900",
    "03048100", "03048200", "03048300", "03048400", "03048500", "03048600", "03048700", "03048800",
    "03048900", "03049100", "03049200", "03049300", "03049400", "03049500", "03049600", "03049700",
    "03049910", "03049920", "03049930", "03052000", "03053100", "03053200", "03053900", "03054100",
    "03054200", "03054300", "03054400", "03054910", "03054920", "03054930", "03054990", "03055100",
    "03055200", "03055300", "03055400", "03055910", "03055920", "03055930", "03055990", "03056100",
    "03056200", "03056300", "03056400", "03056910", "03056920", "03056930", "03056990", "03057100",
    "03057200", "03057900", "03061110", "03061190", "03061200", "03061400", "03061500", "03061600",
    "03061700", "03061900", "03063100", "03063200", "03063300", "03063400", "03063500", "03063600",
    "03063900", "03069100", "03069200", "03069300", "03069400", "03069500", "03069900", "03071100",
    "03071200", "03071900", "03072100", "03072200", "03072900", "03073100", "03073200", "03073910",
    "03073990", "03074200", "03074300", "03074900", "03075100", "03075200", "03075900", "03076000",
    "03077100", "03077200", "03077900", "03078100", "03078200", "03078300", "03078400", "03078700",
    "03078800", "03079100", "03079200", "03079900", "03081100", "03081200", "03081900", "03082100",
    "03082200", "03082900", "03083000", "03089010", "03089020", "03089090"]).map (fun code => (code, 10))

@[noinline] def earlyValueTariffItems : List (String × Int) :=
  (["02011000", "02012000", "02013000", "02021000", "02022000", "02023000", "02031100", "02031200",
    "02031900", "02032100", "02032200", "02032910", "02032990", "02041000", "02042100", "02042200",
    "02042300", "02043000", "02044100", "02044200", "02044310", "02044390", "02045000", "02050000",
    "02061000", "02062100", "02062200", "02062900", "02063000", "02064100", "02064900", "02068000",
    "02069000", "02071100", "02071200", "02071310", "02071320", "02071390", "02071410", "02071420",
    "02071490", "02072400", "02072500", "02072610", "02072620", "02072630", "02072690", "02072710",
    "02072720", "02072730", "02072790", "02074100", "02074200", "02074300", "02074400", "02074510",
    "02074590", "02075100", "02075300", "02075400", "02075510", "02075590", "02076010", "02076090",
    "02081000", "02083000", "02084010", "02084090", "02085010", "02085090", "02086000", "02089000",
    "02091000", "02099000", "02101100", "02101200", "02101910", "02101990", "02102010", "02102020",
    "02102090", "02109100", "02109200", "02109310", "02109390", "02109910", "02109990"]).map (fun code => (code, 10)) ++
  (["07011000", "07019000", "07020000", "07031000", "07032000", "07039000", "07041000", "07042000",
    "07049000", "07051100", "07051900", "07052100", "07052900", "07061000", "07069000", "07081000",
    "07082000", "07089000", "07092000", "07093000", "07094000", "07095100", "07095200", "07095300",
    "07095400", "07095500", "07095600", "07095900", "07096000", "07097000", "07099100", "07099200",
    "07099300", "07099910", "07099920", "07099930", "07099940", "07099950", "07099990", "07101000",
    "07102100", "07102200", "07102900", "07103000", "07104000", "07108000", "07109000", "07112000",
    "07114000", "07115100", "07115900", "07119000", "07122000", "07123100", "07123200", "07123300",
    "07123400", "07123900", "07129000", "07131000", "07132000", "07133100", "07133200", "07133300",
    "07133400", "07133500", "07133900", "07134000", "07135000", "07136000", "07139000", "07141000",
    "07142000", "07143000", "07144000", "07145000", "07149000", "0707"]).map (fun code => (code, 0)) ++
  (["08011100", "08011200", "08011900", "08012100", "08012200", "08013100", "08013200", "08021100",
    "08021200", "08022100", "08022200", "08023100", "08023200", "08024100", "08024200", "08025100",
    "08025200", "08026100", "08026200", "08027000", "08028000", "08029100", "08029200", "08029910",
    "08029990", "08031000", "08039000", "08041000", "08042000", "08043000", "08044000", "08045000",
    "08051000", "08052100", "08052200", "08052900", "08054000", "08055000", "08059000", "08061000",
    "08062000", "08071100", "08071900", "08072000", "08081000", "08083000", "08084000", "08091000",
    "08092100", "08092900", "08093000", "08094000", "08101000", "08102000", "08103000", "08104000",
    "08105000", "08106000", "08107000", "08109000", "08111000", "08112000", "08119000"]).map (fun code => (code, 0)) ++
  (["08121000", "08129000", "08131000", "08132000", "08133000", "08134000", "08135000", "08140000"]).map (fun code => (code, 10)) ++
  (["15011000", "15012000", "15019000", "15021010", "15021090", "15029000", "15030010", "15030020",
    "15030090", "15041000", "15042000", "15043000", "15060010", "15060090", "15071000", "15079000",
    "15081000", "15089000", "15092000", "15093000", "15094000", "15099000", "15101000", "15109000",
    "15111000", "15119000", "15121100", "15121900", "15122100", "15122900", "15131100", "15131910",
    "15131990", "15132100", "15132900", "15141100", "15141900", "15149100", "15149900", "15151100",
    "15151900", "15152100", "15152900", "15153000", "15155010", "15155090", "15156000", "15159010",
    "15159090", "15162010", "15162090", "15163000", "15171000", "15179000", "15200010", "15200020",
    "15211000", "15219010", "15219090", "15220000", "1505", "1518"]).map (fun code => (code, 10)) ++
  (["15161000"]).map (fun code => (code, 30)) ++
  (["12011000", "12019000", "12023000", "12024100", "12024200", "12030000", "12040000", "12051000",
    "12059000", "12060000", "12071000", "12072100", "12072900", "12073000", "12074000", "12075000",
    "12076000", "12077000", "12079100", "12079900", "12081000", "12089000", "12091000", "12092100",
    "12092200", "12092300", "12092400", "12092500", "12092900", "12093000", "12099100", "12099900",
    "12101000", "12102000", "12112000", "12113000", "12114000", "12115000", "12116000", "12119090",
    "12122100", "12122900", "12129100", "12129200", "12129300", "12129400", "12129900", "12130000",
    "12141000", "12149000"]).map (fun code => (code, 10)) ++
  (["12119010", "12119020", "12119030"]).map (fun code => (code, 15)) ++
  (["16021000", "16022000", "16023100", "16023200", "16023900", "16024100", "16024200", "16024900",
    "16025000", "16029000", "16030000", "16041100", "16041200", "16041300", "16041400", "16041500",
    "16041600", "16041700", "16041800", "16041900", "16042000", "16043100", "16043200", "16051000",
    "16052100", "16052900", "16053000", "16054000", "16055100", "16055200", "16055300", "16055400",
    "16055500", "16055600", "16055700", "16055800", "16055900", "16056100", "16056200", "16056300",
    "16056900", "1601"]).map (fun code => (code, 10)) ++
  (["04011000", "04012000", "04014000", "04015000", "04021000", "04022100", "04022910", "04022920",
    "04022990", "04029110", "04029190", "04029920", "04029990", "04032000", "04039000", "04051000",
    "04052000", "04059010", "04059090", "04061000", "04062000", "04063000", "04064000", "04069000",
    "04071100", "04071900", "04072100", "04072900", "04079000", "04081100", "04081900", "04089100",
    "04089900", "04090000", "04101000", "04109000"]).map (fun code => (code, 10)) ++
  (["04041000", "04049000"]).map (fun code => (code, 30)) ++
  (["01012100", "01012900", "01013000", "01019000", "01022100", "01022900", "01023100", "01023900",
    "01029000", "01031000", "01039100", "01039200", "01041000", "01042000", "01051100", "01051200",
    "01051300", "01051400", "01051500", "01059400", "01059900", "01061100", "01061210", "01061290",
    "01061300", "01061400", "01061900", "01062000", "01063100", "01063200", "01063300", "01063900",
    "01064100", "01064900", "01069000"]).map (fun code => (code, 10)) ++
  (["09011110", "09011120", "09011190", "09011200", "09012100", "09012200", "09019000", "09021000",
    "09022000", "09023000", "09024000", "09030000", "09041100", "09041200", "09042100", "09042200",
    "09051000", "09052000", "09061100", "09061900", "09062000", "09071000", "09072000", "09081100",
    "09081200", "09082100", "09082200", "09083100", "09083200", "09092100", "09092200", "09093100",
    "09093200", "09096100", "09096200", "09101100", "09101210", "09101290", "09102000", "09103000",
    "09109100", "09109900"]).map (fun code => (code, 10)) ++
  (["11010010", "11010090", "11051000", "11052000"]).map (fun code => (code, 0)) ++
  (["11022000", "11029000", "11031100", "11031300", "11031900", "11032000", "11041200", "11041900",
    "11042200", "11042300", "11042900", "11043000", "11061000", "11062000", "11063000", "11071000",
    "11072000", "11081100", "11081200", "11081300", "11081400", "11081900", "11082000", "11090000"]).map (fun code => (code, 10)) ++
  (["10011100", "10011900", "10019100", "10019900", "10021000", "10029000", "10031000", "10039000",
    "10041000", "10049000", "10051000", "10059000", "10061000", "10062000", "10063000", "10064000",
    "10071000", "10079000", "10081000", "10082100", "10082900", "10083000", "10084000", "10085000",
    "10086000", "10089000"]).map (fun code => (code, 10)) ++
  (["05010000", "05021000", "05029000", "05040000", "05051000", "05059000", "05061000", "05069000",
    "05071000", "05079010", "05079090", "05100000", "05111000", "05119100", "05119910", "05119920",
    "05119930", "05119990", "0508"]).map (fun code => (code, 10)) ++
  (["06011000", "06012000", "06021000", "06022000", "06023000", "06024000", "06029000", "06031100",
    "06031200", "06031300", "06031400", "06031500", "06031900", "06039000", "06042000", "06049000"]).map (fun code => (code, 10)) ++
  (["13012000", "13019000", "13021100", "13021200", "13021300", "13021400", "13021900", "13022000",
    "13023100", "13023200", "13023900"]).map (fun code => (code, 10)) ++
  (["14011000", "14012000", "14019000", "14042000", "14049010", "14049090"]).map (fun code => (code, 10))

def valueTariffItems : List (String × Int) :=
  (["25010010", "25010020", "25010090"].map (fun code => (code, 30))) ++
  (valueTariffHeadings ++
   ["25041000", "25049000", "25051000", "25059000", "25061000", "25062010", "25062090",
    "25081000", "25083000", "25084000", "25085000", "25086000", "25087000", "25090000", "25101000", "25102000",
    "25111000", "25112000", "25131000", "25132000", "25140010", "25140090", "25151100", "25151200", "25152000",
    "25161100", "25161200", "25162000", "25169000", "25171000", "25172000", "25173000", "25174100", "25174900",
    "25181000", "25182000", "25191000", "25199000", "25201000", "25202010", "25202090", "25210000",
    "25221000", "25222000", "25223000", "25231010", "25231090", "25232110", "25232190", "25232910", "25232990",
    "25233010", "25233090", "25239010", "25239090", "25241000", "25249000", "25251000", "25252000", "25253000",
    "25261010", "25261090", "25262000", "25280000", "25291000", "25292100", "25292200", "25293000",
    "25301000", "25302000", "25309000",
    "26011100", "26011200", "26012000", "26020000", "26030000", "26040000", "26050000", "26060000",
    "26070000", "26080000", "26090000", "26100000", "26110000", "26121000", "26122000", "26131000",
    "26139000", "26140000", "26151000", "26159000", "26161000", "26169010", "26169090", "26171000",
    "26179000", "26180000", "26190000", "26201100", "26201900", "26202100", "26202900", "26203000",
    "26204000", "26206000", "26209100", "26209900", "26211000", "26219000",
    "28011000", "28012000", "28013000", "28020000", "28030000", "28041000", "28042100", "28042900",
    "28043000", "28044000", "28045000", "28046100", "28046900", "28047000", "28048000", "28049000",
    "28051100", "28051200", "28051900", "28053000", "28054000", "28061000", "28062000", "28070000",
    "28080000", "28091000", "28092000", "28100000", "28111100", "28111200", "28111900", "28112100",
    "28112200", "28112900", "28121100", "28121200", "28121300", "28121400", "28121500", "28121600",
    "28121700", "28121900", "28129000", "28131000", "28139000", "28141000", "28142000", "28151100",
    "28151200", "28152000", "28153000", "28161000", "28164000", "28170000", "28181000", "28182000",
    "28183000", "28191000", "28199000", "28201000", "28209000", "28211000", "28212000", "28220000",
    "28230000", "28241000", "28249000", "28251000", "28252000", "28253000", "28254000", "28255000",
    "28256000", "28257000", "28258000", "28259000", "28261200", "28261900", "28263000", "28269000",
    "28271000", "28272000", "28273100", "28273200", "28273500", "28273900", "28274100", "28274900",
    "28275100", "28275900", "28276000", "28281000", "28291100", "28291900", "28299000", "28301000",
    "28309000", "28311000", "28319000", "28321000", "28322000", "28323000", "28331100", "28331900",
    "28332100", "28332200", "28332400", "28332500", "28332700", "28332900", "28333000", "28334000",
    "28341000", "28342100", "28342900", "28351000", "28352200", "28352400", "28352500", "28352600",
    "28352900", "28353100", "28353900", "28362000", "28363000", "28364000", "28365000", "28366000",
    "28369100", "28369200", "28369900", "28371100", "28371900", "28372000", "28391100", "28391900",
    "28399000", "28401100", "28401900", "28402000", "28403000", "28413000", "28415000", "28416100",
    "28416900", "28417000", "28418000", "28419000", "28421000", "28429000", "28431000", "28432100",
    "28432900", "28433000", "28439000", "28441000", "28442000", "28443000", "28444100", "28444200",
    "28444300", "28444400", "28445000", "28451000", "28452000", "28453000", "28454000", "28459000",
    "28461000", "28469000", "28470000", "28491000", "28492000", "28499000", "28500000", "28521000",
    "28529000", "28531000", "28539000",
    "29011000", "29012100", "29012200", "29012300", "29012400", "29012900", "29021100", "29021900",
    "29022000", "29023000", "29024100", "29024200", "29024300", "29024400", "29025000", "29026000",
    "29027000", "29029010", "29029090", "29031100", "29031200", "29031300", "29031400", "29031500",
    "29031910", "29031990", "29032100", "29032200", "29032300", "29032900", "29034100", "29034200",
    "29034300", "29034400", "29034500", "29034600", "29034700", "29034800", "29034900", "29035110",
    "29035190", "29035900", "29036100", "29036200", "29036900", "29037100", "29037200", "29037300",
    "29037400", "29037500", "29037600", "29037700", "29037800", "29037900", "29038100", "29038200",
    "29038300", "29038900", "29039100", "29039200", "29039300", "29039400", "29039900", "29041000",
    "29042000", "29043100", "29043200", "29043300", "29043400", "29043500", "29043600", "29049100",
    "29049900", "29051100", "29051200", "29051300", "29051400", "29051600", "29051700", "29051900",
    "29052200", "29052900", "29053100", "29053200", "29053900", "29054100", "29054200", "29054300",
    "29054400", "29054500", "29054900", "29055100", "29055900", "29061100", "29061200", "29061300",
    "29061900", "29062100", "29062900", "29071100", "29071200", "29071300", "29071500", "29071900",
    "29072100", "29072200", "29072300", "29072900", "29081100", "29081900", "29089100", "29089200",
    "29089900", "29091100", "29091900", "29092000", "29093000", "29094100", "29094300", "29094400",
    "29094900", "29095000", "29096000", "29101000", "29102000", "29103000", "29104000", "29105000",
    "29109000", "29110000", "29121100", "29121200", "29121900", "29122100", "29122900", "29124100",
    "29124200", "29124900", "29125000", "29126000", "29130000", "29141100", "29141200", "29141300",
    "29141900", "29142200", "29142300", "29142900", "29143100", "29143900", "29144000", "29145000",
    "29146100", "29146200", "29146900", "29147100", "29147900", "29151100", "29151200", "29151300",
    "29152100", "29152400", "29152900", "29153100", "29153200", "29153300", "29153600", "29153900",
    "29154000", "29155000", "29156000", "29157000", "29159000", "29161100", "29161200", "29161300",
    "29161400", "29161500", "29161600", "29161900", "29162000", "29163100", "29163200", "29163400",
    "29163900", "29171100", "29171200", "29171300", "29171400", "29171900", "29172000", "29173200",
    "29173300", "29173400", "29173500", "29173600", "29173700", "29173900", "29181100", "29181200",
    "29181300", "29181400", "29181500", "29181600", "29181700", "29181800", "29181900", "29182100",
    "29182200", "29182300", "29182900", "29183000", "29189100", "29189900", "29191000", "29199000",
    "29201100", "29201900", "29202100", "29202200", "29202300", "29202400", "29202900", "29203000",
    "29209000", "29211100", "29211200", "29121300", "29121400", "29211900", "29212100", "29212200",
    "29212900", "29213000", "29214100", "29214200", "29214300", "29214400", "29214500", "29214600",
    "29214900", "29215100", "29215900", "29221100", "29221200", "29221400", "29221500", "29221600",
    "29221700", "29221800", "29221900", "29222100", "29222900", "29223100", "29223900", "29224100",
    "29224200", "29224300", "29224400", "29224900", "29225000", "29231000", "29232000", "29233000",
    "29234000", "29239000", "29241100", "29241200", "29241900", "29242100", "29242300", "29242400",
    "29242500", "29242900", "29251100", "29251200", "29251900", "29252100", "29252900", "29261000",
    "29262000", "29263000", "29264000", "29269000", "29270000", "29280000", "29291000", "29299000",
    "29301000", "29302000", "29303000", "29304000", "29306000", "29307000", "29308000", "29309000",
    "29311000", "29312000", "29314100", "29314200", "29314300", "29314400", "29314500", "29314600",
    "29314700", "29314800", "29314900", "29315100", "29315200", "29315300", "29315400", "29315900",
    "29319000", "29321100", "29321200", "29321300", "29321400", "29321900", "29322000", "29329100",
    "29329200", "29329300", "29329400", "29329500", "29329600", "29329900", "29331100", "29331900",
    "29332100", "29332900", "29333100", "29333200", "29333300", "29333400", "29333500", "29333600",
    "29333700", "29333900", "29334100", "29334900", "29335200", "29335300", "29335400", "29335500",
    "29335900", "29336100", "29336910", "29336990", "29337100", "29337200", "29337900", "29339100",
    "29339200", "29339900", "29341000", "29342000", "29343000", "29349100", "29349200", "29349900",
    "29351000", "29352000", "29353000", "29354000", "29355000", "29359000", "29362100", "29362200",
    "29362300", "29362400", "29362500", "29362600", "29362700", "29362800", "29362900", "29369000",
    "29371100", "29371200", "29371900", "29372100", "29372200", "29372300", "29372900", "29375000",
    "29379000", "29381000", "29389000", "29391100", "29391900", "29392000", "29393000", "29394100",
    "29394200", "29394300", "29394400", "29394500", "29394900", "29395100", "29395900", "29396100",
    "29396200", "29396300", "29396900", "29397200", "29397900", "29398000", "29400000", "29411000",
    "29412000", "29413000", "29414000", "29415000", "29419000", "30012000", "30019000",
    "31010000", "31021000", "31022100", "31022900", "31023000", "31024000", "31025000", "31026000",
    "31028000", "31029000", "31031100", "31031900", "31039000", "31042000", "31043000", "31049000",
    "31051000", "31052000", "31053000", "31054000", "31055100", "31055900", "31056000", "31059000",
    "32011000", "32012000", "32019000", "32021000", "32029000", "32030000", "32041100", "32041200",
    "32041300", "32041400", "32041500", "32041600", "32041700", "32041800", "32041900", "32042000",
    "32049000", "32050000", "32061100", "32061910", "32061990", "32062000", "32064100", "32064200",
    "32064900", "32065000", "32071000", "32072000", "32073000", "32074000", "32081000", "32082000",
    "32089000", "32091000", "32099000", "32100000", "32110000", "32121000", "32129000", "32131000",
    "32139000", "32141000", "32149000", "32151100", "32151900", "32159000",
    "33011200", "33011300", "33011900", "33012400", "33012500", "33012900", "33013000", "33019000",
    "33021000", "33029010", "33029019", "33030000", "33041010", "33041090", "33042000", "33043000",
    "33049100", "33049910", "33049920", "33049990", "33051000", "33052000", "33053000", "33059000",
    "33061000", "33062000", "33069000", "33071000", "33072000", "33073000", "33074100", "33074910",
    "33074990", "33079000",
    "34011100", "34011900", "34012000", "34013000", "34023100", "34023900", "34024100", "34024200",
    "34024900", "34025000", "34029000", "34031100", "34031900", "34039100", "34039900", "34042000",
    "34049000", "34051000", "34052000", "34053000", "34054000", "34059000", "34060000", "34070000",
    "35011000", "35019000", "35021100", "35021900", "35022000", "35029000", "35030000", "35040000",
    "35051000", "35052000", "35061000", "35069100", "35069900", "35071000", "35079000",
    "36010000", "36020000", "36031000", "36032000", "36033000", "36034000", "36035000", "36036000",
    "36050000", "36061000", "36069000",
    "37011000", "37012000", "37013000", "37019100", "37019900", "37021000", "37023100", "37023200",
    "37023900", "37024100", "37024200", "37024300", "37024400", "37025200", "37025300", "37025400",
    "37025500", "37025600", "37029600", "37029700", "37029800", "37031000", "37032000", "37039000",
    "37040000", "37050000", "37061000", "37069000", "37071000", "37079000",
    "38011000", "38012000", "38013000", "38019000", "38021000", "38029000", "38030000", "38040000",
    "38051000", "38059000", "38061000", "38062000", "38063000", "38069000", "38070000", "38085200",
    "38085900", "38086100", "38086200", "38086900", "38089110", "38089120", "38089190", "38089200",
    "38089300", "38089410", "38089490", "38089910", "38089920", "38089990", "38091000", "38099100",
    "38099200", "38099300", "38101000", "38109000", "38111100", "38111900", "38112100", "38112900",
    "38119000", "38121000", "38122000", "38123100", "38123900", "38130000", "38140000", "38151100",
    "38151200", "38151900", "38159000", "38160000", "38170000", "38180000", "38190000", "38200000",
    "38210000", "38221100", "38221200", "38221300", "38221900", "38229000", "38231100", "38231200",
    "38231300", "38231900", "38237000", "38241000", "38243000", "38244000", "38245000", "38246000",
    "38248100", "38248200", "38248300", "38248400", "38248500", "38248600", "38248700", "38248800",
    "38249100", "38249200", "38249900", "38251000", "38252000", "38253000", "38254100", "38254900",
    "38255000", "38256100", "38256900", "38259000", "38260000", "38271100", "38271200", "38271300",
    "38271400", "38272000", "38273110", "38273120", "38273130", "38273190", "38273210", "38273220",
    "38273290", "38273900", "38274000", "38275100", "38275900", "38276110", "38276120", "38276190",
    "38276210", "38276290", "38276310", "38276320", "38276330", "38276340", "38276390", "38276410",
    "38276420", "38276490", "38276510", "38276520", "38276590", "38276810", "38276890", "38276900",
    "38279000",
    "39011000", "39012000", "39013000", "39014000", "39019000", "39021000", "39022000", "39023000",
    "39029000", "39031100", "39031900", "39032000", "39033000", "39039000", "39041000", "39042100",
    "39042200", "39043000", "39044000", "39045000", "39046100", "39046900", "39049000", "39051200",
    "39051900", "39052100", "39052900", "39053000", "39059100", "39059900", "39061000", "39069000",
    "39071000", "39072100", "39072900", "39073000", "39074000", "39075000", "39076100", "39076900",
    "39077000", "39079100", "39079900", "39081000", "39089000", "39091000", "39092000", "39093100",
    "39093900", "39094000", "39095000", "39100000", "39111000", "39112000", "39119000", "39121100",
    "39121200", "39122000", "39123100", "39123900", "39129000", "39131000", "39139000", "39140000",
    "39151000", "39152000", "39153000", "39159000", "39161020", "39161090", "39162010", "39162090",
    "39169010", "39169090", "39171000", "39172100", "39172200", "39172300", "39172900", "39173100",
    "39173210", "39173290", "39173310", "39173390", "39173910", "39173920", "39173990", "39174000",
    "39181000", "39189000", "39191000", "39199000", "39201010", "39201020", "39201090", "39202010",
    "39202090", "39203000", "39204310", "39204390", "39204900", "39205100", "39205900", "39206100",
    "39206210", "39206290", "39206310", "39206390", "39206900", "39207100", "39207300", "39207900",
    "39209100", "39209210", "39209290", "39209300", "39209400", "39209900", "39211110", "39211190",
    "39211210", "39211290", "39211310", "39211390", "39211400", "39211900", "39219010", "39219090",
    "39221000", "39222000", "39229000", "39231010", "39231090", "39232100", "39232110", "39232190",
    "39232900", "39232910", "39232990", "39233000", "39234000", "39235000", "39239000", "39241000",
    "39249000", "39251000", "39252000", "39253000", "39259000", "39261000", "39262000", "39263010",
    "39263090", "39264000", "39269010", "39269020", "39269090",
    "40011000", "40012100", "40012200", "40012900", "40013000", "40021100", "40021900", "40022000",
    "40023100", "40023900", "40024100", "40024900", "40025100", "40025900", "40026000", "40027000",
    "40028000", "40029100", "40029900", "40030000", "40040000", "40051000", "40052000", "40059100",
    "40059900", "40061000", "40069000", "40070000", "40081100", "40081900", "40082110", "40082120",
    "40082130", "40082190", "40082900", "40091110", "40091190", "40091210", "40091290", "40092110",
    "40092190", "40092210", "40092290", "40093110", "40093190", "40093210", "40093290", "40094110",
    "40094190", "40094210", "40094290", "40101100", "40101200", "40101900", "40103100", "40103200",
    "40103300", "40103400", "40103500", "40103600", "40103900", "40111000", "40112000", "40113000",
    "40114000", "40115000", "40117000", "40118000", "40119000", "40121100", "40121200", "40121300",
    "40121900", "40122010", "40122090", "40129090", "40131000", "40132000", "40139000", "40141000",
    "40149010", "40149020", "40149090", "40151200", "40151900", "40159000", "40161000", "40169100",
    "40169200", "40169300", "40169400", "40169500", "40169900", "40170000",
    "41012000", "41015000", "41019000", "41021000", "41022100", "41022900", "41032000", "41033000",
    "41039000", "41041100", "41041900", "41044100", "41044900", "41051000", "41053000", "41062100",
    "41062200", "41063100", "41063200", "41064000", "41069100", "41069200", "41071100", "41071200",
    "41071900", "41079100", "41079200", "41079900", "41120000", "41131000", "41132000", "41133000",
    "41139000", "41141000", "41142000", "41151000", "41152000",
    "42010000", "42021100", "42021200", "42021900", "42022100", "42022200", "42022900", "42023100",
    "42023200", "42023900", "42029110", "42029120", "42029190", "42029210", "42029220", "42029290",
    "42029910", "42029920", "42029930", "42029990", "42031000", "42032100", "42032900", "42033000",
    "42034000", "42050000", "42060000",
    "43011000", "43013000", "43016000", "43018000", "43019000", "43021100", "43021900", "43022000",
    "43023000", "43031000", "43039000", "43040000",
    "44011100", "44011200", "44012100", "44012200", "44013100", "44013200", "44013900", "44014100",
    "44014900", "44021000", "44022000", "44029000", "44031100", "44031200", "44032100", "44032200",
    "44032300", "44032400", "44032500", "44032600", "44034100", "44034200", "44034900", "44039100",
    "44039300", "44039400", "44039500", "44039600", "44039700", "44039800", "44039900", "44041000",
    "44042000", "44050000", "44061100", "44061200", "44069100", "44069200", "44071100", "44071200",
    "44071300", "44071400", "44071910", "44072110", "44072190", "44072200", "44072310", "44072390",
    "44072500", "44072600", "44072700", "44072800", "44072900", "44079100", "44079200", "44079300",
    "44079400", "44079500", "44079600", "44079700", "44079910", "44079920", "44079930", "44079990",
    "44081000", "44083100", "44083900", "44089000", "44091010", "44091090", "44092100", "44092211",
    "44092212", "44092290", "44092900", "44101100", "44101200", "44101900", "44109000", "44111200",
    "44111300", "44111400", "44119200", "44119300", "44119400", "44121000", "44123100", "44123300",
    "44123400", "44123900", "44124100", "44124200", "44124900", "44125100", "44125200", "44125900",
    "44129100", "44129200", "44129900", "44130000", "44141000", "44149000", "44151000", "44152000",
    "44160000", "44170000", "44181100", "44181900", "44182100", "44182900", "44183000", "44184000",
    "44185000", "44187300", "44187400", "44187500", "44187900", "44188100", "44188200", "44188300",
    "44188900", "44189100", "44189200", "44189900", "44191100", "44191200", "44191900", "44192000",
    "44199000", "44201100", "44201900", "44209010", "44209090", "44211000", "44212000", "44219100",
    "44219910", "44219920", "44219930", "44219940", "44219990",
    "45011000", "45019000", "45020000", "45031000", "45039000", "45041000", "45049010", "45049090",
    "46012100", "46012200", "46012900", "46019200", "46019300", "46019400", "46019910", "46019990",
    "46021100", "46021200", "46021900", "46029000",
    "47010000", "47020000", "47031100", "47031900", "47032100", "47032900", "47041100", "47041900",
    "47042100", "47042900", "47050000", "47061000", "47062000", "47063000", "47069100", "47069200",
    "47069300", "47071000", "47072000", "47073000", "47079000",
    "48010000", "48021000", "48022000", "48024000", "48025400", "48025500", "48025600", "48025700",
    "48025800", "48026100", "48026210", "48026290", "48026900", "48030000", "48041100", "48041900",
    "48042100", "48042900", "48043100", "48043900", "48044100", "48044200", "48044900", "48045100",
    "48045200", "48045900", "48051100", "48051200", "48051900", "48052400", "48052500", "48053000",
    "48054000", "48055000", "48059100", "48059200", "48059300", "48061000", "48062000", "48063000",
    "48064000", "48070000", "48081000", "48084000", "48089000", "48092000", "48099000", "48101300",
    "48101400", "48101900", "48102210", "48102290", "48102910", "48102990", "48103100", "48103200",
    "48103900", "48109200", "48109900", "48111010", "48111090", "48114110", "48114190", "48114900",
    "48115110", "48115190", "48115910", "48115990", "48116010", "48116020", "48116090", "48119010",
    "48119020", "48119090", "48120000", "48131000", "48132000", "48139000", "48142000", "48149000",
    "48162000", "48169000", "48171010", "48171090", "48172000", "48173000", "48181000", "48182000",
    "48183000", "48185000", "48189000", "48191000", "48192000", "48193000", "48194000", "48195000",
    "48196000", "48201000", "48202000", "48203000", "48204000", "48205000", "48209000", "48211010",
    "48211090", "48219000", "48221000", "48229000", "48232000", "48234000", "48236100", "48236900",
    "48237000", "48239010", "48239020", "48239030", "48239090",
    "49011000", "49019100", "49019910", "49019920", "49019990", "49021000", "49029000", "49030000",
    "49040000", "49052000", "49059000", "49060000", "49070010", "49070020", "49070090", "49081000",
    "49089000", "49090000", "49100000", "49111000", "49119100", "49119910", "49119990",
    "50010000", "50020000", "50030000", "50040000", "50050000", "50060000", "50071000", "50072000",
    "50079000",
    "51011100", "51011900", "51012100", "51012900", "51013000", "51021100", "51021900", "51022000",
    "51031000", "51032000", "51033000", "51040000", "51051000", "51052100", "51052900", "51053100",
    "51053900", "51054000", "51061000", "51062000", "51071000", "51072000", "51081000", "51082000",
    "51091000", "51099000", "51100000", "51111100", "51111900", "51112000", "51113000", "51119000",
    "51121100", "51121900", "51122000", "51123000", "51129000", "51130000",
    "52010000", "52021000", "52029100", "52029900", "52030000", "52041100", "52041900", "52042000",
    "52051100", "52051200", "52051300", "52051400", "52051500", "52052100", "52052200", "52052300",
    "52052400", "52052600", "52052700", "52052800", "52053100", "52053200", "52053300", "52053400",
    "52053500", "52054100", "52054200", "52054300", "52054400", "52054600", "52054700", "52054800",
    "52061100", "52061200", "52061300", "52061400", "52061500", "52062100", "52062200", "52062300",
    "52062400", "52062500", "52063100", "52063200", "52063300", "52063400", "52063500", "52064100",
    "52064200", "52064300", "52064400", "52064500", "52071000", "52079000", "52081100", "52081200",
    "52081300", "52081900", "52082100", "52082200", "52082300", "52082900", "52083100", "52083200",
    "52083300", "52083900", "52084100", "52084200", "52084300", "52084900", "52085100", "52085200",
    "52085900", "52091100", "52091200", "52091900", "52092100", "52092200", "52092900", "52093100",
    "52093200", "52093900", "52094100", "52094200", "52094300", "52094900", "52095100", "52095200",
    "52095900", "52101100", "52101900", "52102100", "52102900", "52103100", "52103200", "52103900",
    "52104100", "52104900", "52105100", "52105900", "52111100", "52111200", "52111900", "52112000",
    "52113100", "52113200", "52113900", "52114100", "52114200", "52114300", "52114900", "52115100",
    "52115200", "52115900", "52121100", "52121200", "52121300", "52121400", "52121500", "52122100",
    "52122200", "52122300", "52122400", "52122500",
    "53011000", "53012100", "53012900", "53013000", "53021000", "53029000", "53031000", "53039000",
    "53050000", "53061000", "53062000", "53071000", "53072000", "53081000", "53082000", "53089000",
    "53091100", "53091900", "53092100", "53092900", "53101000", "53109000", "53110000",
    "54011000", "54012000", "54021100", "54021900", "54022000", "54023100", "54023200", "54023300",
    "54023400", "54023900", "54024400", "54024500", "54024600", "54024700", "54024800", "54024900",
    "54025100", "54025200", "54025300", "54025900", "54026100", "54026200", "54026300", "54026900",
    "54031000", "54033100", "54033200", "54033300", "54033900", "54034100", "54034200", "54034900",
    "54041190", "54041210", "54041290", "54041910", "54041990", "54049010", "54049090", "54050090",
    "54060000", "54071000", "54072000", "54073000", "54074100", "54074200", "54074300", "54074400",
    "54075100", "54075200", "54075300", "54075400", "54076100", "54076900", "54077100", "54077200",
    "54077300", "54077400", "54078100", "54078200", "54078300", "54078400", "54079100", "54079200",
    "54079300", "54079400", "54081000", "54082100", "54082200", "54082300", "54082400", "54083100",
    "54083200", "54083300", "54083400",
    "55011100", "55011900", "55012000", "55013000", "55014000", "55019000", "55021000", "55029000",
    "55031100", "55031900", "55032000", "55033000", "55034000", "55039000", "55041000", "55049000",
    "55051000", "55052000", "55061000", "55062000", "55063000", "55064000", "55069000", "55070000",
    "55081000", "55082000", "55091100", "55091200", "55092100", "55092200", "55093100", "55093200",
    "55094100", "55094200", "55095100", "55095200", "55095300", "55095900", "55096100", "55096200",
    "55096900", "55099100", "55099200", "55099900", "55101100", "55101200", "55102000", "55103000",
    "55109000", "55111000", "55112000", "55113000", "55121100", "55121900", "55122100", "55122900",
    "55129100", "55129900", "55131100", "55131200", "55131300", "55131900", "55132100", "55132300",
    "55132900", "55133100", "55133900", "55134100", "55134900", "55141100", "55141200", "55141900",
    "55142100", "55142200", "55142300", "55142900", "55143000", "55144100", "55144200", "55144300",
    "55144900", "55151100", "55151200", "55151300", "55151900", "55152100", "55152200", "55152900",
    "55159100", "55159900", "55161100", "55161200", "55161300", "55161400", "55162100", "55162200",
    "55162300", "55162400", "55163100", "55163200", "55163300", "55163400", "55164100", "55164200",
    "55164300", "55164400", "55169100", "55169200", "55169300", "55169400",
    "56012100", "56012200", "56012900", "56013000", "56021000", "56022100", "56022900", "56029000",
    "56031100", "56031200", "56031300", "56031400", "56039100", "56039200", "56039300", "56039400",
    "56041000", "56049000", "56050000", "56060000", "56072100", "56072900", "56074100", "56074900",
    "56075000", "56079010", "56079090", "56081100", "56081900", "56089000", "56090000",
    "57011000", "57019000", "57021000", "57022000", "57023100", "57023200", "57023900", "57024100",
    "57024200", "57024900", "57025000", "57029100", "57029200", "57029900", "57031000", "57032100",
    "57032900", "57033100", "57033900", "57039000", "57041000", "57042000", "57049000", "57050000",
    "58011000", "58012100", "58012200", "58012300", "58012600", "58012700", "58013100", "58013200",
    "58013300", "58013600", "58013700", "58019000", "58021000", "58022000", "58023000", "58030000",
    "58041000", "58042100", "58042900", "58043000", "58050000", "58061000", "58062000", "58063100",
    "58063200", "58063900", "58064000", "58071000", "58079000", "58081000", "58089000", "58090000",
    "58101010", "58101090", "58109110", "58109190", "58109210", "58109290", "58109910", "58109990",
    "58110000",
    "59011000", "59019000", "59021000", "59022000", "59029000", "59031000", "59032000", "59039000",
    "59041000", "59049000", "59050000", "59061000", "59069110", "59069190", "59069900", "59070000",
    "59080000", "59090000", "59100000", "59111000", "59112000", "59113100", "59113200", "59114000",
    "59119000",
    "60011000", "60012100", "60012200", "60012900", "60019100", "60019200", "60019900", "60024000",
    "60029000", "60031000", "60032000", "60033000", "60034000", "60039000", "60041000", "60049000",
    "60052100", "60052200", "60052300", "60052400", "60053500", "60053600", "60053700", "60053800",
    "60053900", "60054100", "60054200", "60054300", "60054400", "60059000", "60061000", "60062100",
    "60062200", "60062300", "60062400", "60063100", "60063200", "60063300", "60063400", "60064100",
    "60064200", "60064300", "60064400", "60069000",
    "6106",
    "61012000", "61013000", "61019000", "61021000", "61022000", "61023000", "61029000", "61031000",
    "61032200", "61032300", "61032900", "61033100", "61033200", "61033300", "61033900", "61034100",
    "61034200", "61034300", "61034900", "61041300", "61041900", "61042200", "61042300", "61042900",
    "61043100", "61043200", "61043300", "61043900", "61044100", "61044200", "61044300", "61044400",
    "61044900", "61045100", "61045200", "61045300", "61045900", "61046100", "61046200", "61046300",
    "61046900", "61051000", "61052000", "61059000", "61061000", "61062000", "61069000", "61071100",
    "61071200", "61071900", "61072100", "61072200", "61072900", "61079100", "61079900", "61081100",
    "61081900", "61082100", "61082200", "61082900", "61083100", "61083200", "61083900", "61089100",
    "61089200", "61089900", "61091010", "61091090", "61099010", "61099090", "61101100", "61101200",
    "61101900", "61102000", "61103000", "61109000", "61112000", "61113000", "61119000", "61121100",
    "61121200", "61121900", "61122000", "61123100", "61123900", "61124100", "61124900", "61130000",
    "61142000", "61143000", "61149000", "61151000", "61152100", "61152200", "61152900", "61153000",
    "61159400", "61159500", "61159600", "61159900", "61161000", "61169100", "61169200", "61169300",
    "61169900", "61171010", "61171090", "61178000", "61179000",
    "62012000", "62013000", "62014000", "62019000", "62022000", "62023000", "62024000", "62029000",
    "62031100", "62031200", "62031900", "62032200", "62032300", "62032900", "62033100", "62033200",
    "62033300", "62033900", "62034100", "62034200", "62034300", "62034900", "62041100", "62041200",
    "62041300", "62041900", "62042100", "62042200", "62042300", "62042900", "62043100", "62043200",
    "62043300", "62043900", "62044100", "62044210", "62044290", "62044310", "62044390", "62044400",
    "62044900", "62045100", "62045210", "62045290", "62045310", "62045390", "62045900", "62046100",
    "62046200", "62046300", "62046900", "62052010", "62052090", "62053000", "62059000", "62061000",
    "62062000", "62063010", "62063090", "62064000", "62069000", "62071100", "62071900", "62072100",
    "62072200", "62072900", "62079100", "62079900", "62081100", "62081900", "62082100", "62082200",
    "62082900", "62089110", "62089190", "62089210", "62089290", "62089910", "62089990", "62092000",
    "62093000", "62099000", "62101000", "62102000", "62103000", "62104000", "62105000", "62111100",
    "62111200", "62112000", "62113200", "62113300", "62113900", "62114200", "62114300", "62114900",
    "62121000", "62122000", "62123000", "62129000", "62132000", "62139000", "62141010", "62141090",
    "62142010", "62142090", "62143010", "62143090", "62144010", "62144090", "62149010", "62149090",
    "62151000", "62152000", "62159000", "62160000", "62171010", "62171020", "62171030", "62171040",
    "62171090", "62179000",
    "63011000", "63012000", "63013000", "63014000", "63019000", "63021000", "63022100", "63022200",
    "63022900", "63023100", "63023200", "63023900", "63024000", "63025100", "63025300", "63025900",
    "63026000", "63029100", "63029300", "63029900", "63031200", "63031900", "63039100", "63039200",
    "63039900", "63041100", "63041900", "63042000", "63049120", "63049190", "63049220", "63049290",
    "63049320", "63049390", "63049920", "63049990", "63051000", "63052000", "63053200", "63053300",
    "63053900", "63059000", "63061200", "63061900", "63062200", "63062900", "63063000", "63064000",
    "63069000", "63071000", "63072000", "63079000", "63080000", "63090000", "63101000", "63109000",
    "64011000", "64019200", "64019900", "64021200", "64021990", "64022000", "64029100", "64029900",
    "64031200", "64031990", "64032000", "64034000", "64035100", "64035900", "64039100", "64039900",
    "64041110", "64041990", "64042000", "64051000", "64052000", "64059000", "64061000", "64062000",
    "64069000",
    "65010000", "65020000", "65040000", "65050000", "65061000", "65069100", "65069900", "65070000",
    "66011000", "66019100", "66019900", "66020000", "66032000", "66039000",
    "67010000", "67021000", "67029000", "67030000", "67041100", "67041900", "67042000", "67049000",
    "68010000", "68021000", "68022100", "68022300", "68022900", "68029100", "68029200", "68029300",
    "68029900", "68030000", "68041000", "68042100", "68042200", "68042300", "68043000", "68051000",
    "68052000", "68053000", "68061000", "68062000", "68069000", "68071000", "68079000", "68080010",
    "68080090", "68091100", "68091910", "68091990", "68099000", "68101100", "68101900", "68109100",
    "68109900", "68114000", "68118100", "68118210", "68118290", "68118900", "68128000", "68129100",
    "68129900", "68132000", "68138100", "68138900", "68141000", "68149000", "68151100", "68151200",
    "68151300", "68151900", "68152000", "68159100", "68159900",
    "69010000", "69021000", "69022000", "69029000", "69031000", "69032000", "69039000", "69041010",
    "69041090", "69049010", "69051000", "69059000", "69060000", "69072100", "69072200", "69072300",
    "69073000", "69074000", "69091100", "69091200", "69091900", "69099000", "69101000", "69109000",
    "69111000", "69119000", "69120000", "69131000", "69139000", "69141000", "69149000",
    "70010000", "70021000", "70022000", "70023100", "70023200", "70023900", "70031200", "70031900",
    "70032000", "70033000", "70042000", "70049000", "70051000", "70052100", "70052900", "70053000",
    "70060000", "70071110", "70071190", "70071900", "70072110", "70072190", "70072900", "70080000",
    "70091000", "70099100", "70099200", "70101000", "70102000", "70109000", "70111000", "70112000",
    "70119000", "70131000", "70132200", "70132800", "70133300", "70133700", "70134100", "70134200",
    "70134900", "70139110", "70139190", "70139900", "70140010", "70140090", "70151000", "70159000",
    "70161000", "70169000", "70171000", "70172000", "70179000", "70181010", "70181090", "70182000",
    "70189000", "70191100", "70191200", "70191300", "70191400", "70191500", "70191900", "70196100",
    "70196200", "70196300", "70196400", "70196500", "70196600", "70196900", "70197100", "70197200",
    "70197300", "70198000", "70199000", "70200000",
    "71011010", "71011090", "71012110", "71012190", "71012210", "71012290", "71021000", "71022100",
    "71022900", "71023100", "71023900", "71031000", "71039100", "71039900", "71041000", "71042100",
    "71042900", "71049100", "71049900", "71051000", "71059000", "71061000", "71069100", "71069200",
    "71070000", "71081100", "71081200", "71081300", "71082000", "71090000", "71101100", "71101900",
    "71102100", "71102900", "71103100", "71103900", "71104100", "71104900", "71110000", "71123000",
    "71129100", "71129200", "71129900", "71131110", "71131120", "71131190", "71131910", "71131920",
    "71131990", "71132010", "71132020", "71132090", "71141100", "71141900", "71142000", "71151000",
    "71159000", "71161000", "71162000", "71171100", "71171900", "71179000", "71181000", "71189000",
    "72011000", "72012000", "72015000", "72021100", "72021900", "72022100", "72022900", "72023000",
    "72024100", "72024900", "72025000", "72026000", "72027000", "72028000", "72029100", "72029200",
    "72029300", "72029900", "72031000", "72039000", "72041000", "72042100", "72042900", "72043000",
    "72044100", "72044900", "72045000", "72051000", "72052100", "72052900", "72061000", "72069000",
    "72071100", "72071200", "72071900", "72072000", "72081000", "72082500", "72082600", "72082700",
    "72083600", "72083700", "72083800", "72083900", "72084000", "72085100", "72085200", "72085300",
    "72085400", "72089000", "72091500", "72091600", "72091700", "72091800", "72092500", "72092600",
    "72092700", "72092800", "72099000", "72101110", "72101190", "72101210", "72101290", "72102010",
    "72102090", "72103010", "72103090", "72104110", "72104190", "72104910", "72104990", "72105010",
    "72105090", "72106110", "72106190", "72106910", "72106990", "72107010", "72107090", "72109010",
    "72109090", "72111300", "72111400", "72111900", "72112300", "72112900", "72119000", "72121010",
    "72121090", "72122010", "72122090", "72123010", "72123090", "72124010", "72124090", "72125010",
    "72125090", "72126010", "72126090", "72131000", "72132000", "72139100", "72139900", "72141000",
    "72142000", "72143000", "72149100", "72149900", "72151000", "72155000", "72159000", "72161000",
    "72162100", "72162200", "72163100", "72163200", "72163300", "72164000", "72165000", "72166100",
    "72166900", "72169100", "72169900", "72171000", "72172000", "72173000", "72179000", "72181000",
    "72189100", "72189900", "72191100", "72191200", "72191300", "72191400", "72192100", "72192200",
    "72192300", "72192400", "72193100", "72193200", "72193300", "72193400", "72193500", "72199000",
    "72201100", "72201200", "72202000", "72209000", "72210000", "72221100", "72221900", "72222000",
    "72223000", "72224000", "72230000", "72241000", "72249000", "72251100", "72251900", "72253000",
    "72254000", "72255000", "72259100", "72259200", "72259900", "72261100", "72261900", "72262000",
    "72269100", "72269200", "72269900", "72271000", "72272000", "72279000", "72281000", "72282000",
    "72283000", "72284000", "72285000", "72286000", "72287000", "72288000", "72292000", "72299000",
    "73011000", "73012000", "73021000", "73023000", "73024000", "73029000", "73030000", "73041100",
    "73041900", "73042200", "73042300", "73042400", "73042900", "73043100", "73043900", "73044100",
    "73045100", "73045900", "73049000", "73051100", "73051200", "73051900", "73052000", "73053100",
    "73053900", "73059000", "73061100", "73061900", "73062100", "73062900", "73063000", "73064000",
    "73065000", "73066100", "73066900", "73069000", "73071100", "73071900", "73072100", "73072200",
    "73072300", "73072900", "73079100", "73079200", "73079300", "73079900", "73081000", "73082000",
    "73083010", "73083090", "73084000", "73089010", "73089090", "73090000", "73101000", "73102100",
    "73102900", "73110000", "73121000", "73129000", "73130000", "73141200", "73141400", "73141900",
    "73142000", "73143100", "73143900", "73144110", "73144190", "73144200", "73144900", "73145000",
    "73151100", "73151200", "73151900", "73152000", "73158100", "73158200", "73158900", "73159000",
    "73160000", "73170010", "73170090", "73181100", "73181200", "73181300", "73181400", "73181500",
    "73181600", "73181900", "73182100", "73182200", "73182300", "73182400", "73182900", "73194000",
    "73199000", "73201010", "73201090", "73202010", "73202090", "73209010", "73209090", "73211100",
    "73211210", "73211290", "73211910", "73211990", "73218100", "73218200", "73218900", "73219000",
    "73221100", "73221900", "73229000", "73231000", "73239100", "73239200", "73239300", "73239400",
    "73239900", "73241000", "73242100", "73242900", "73249000", "73251000", "73259100", "73259900",
    "73261100", "73261900", "73262000", "73269000",
    "74010000", "74020000", "74031100", "74031200", "74031300", "74031900", "74032100", "74032200",
    "74032900", "74040000", "74050000", "74061000", "74062000", "74071000", "74072100", "74072900",
    "74081100", "74081900", "74082100", "74082200", "74082900", "74091100", "74091900", "74092100",
    "74092900", "74093100", "74093900", "74094000", "74099000", "74101100", "74101200", "74102100",
    "74102200", "74111000", "74112100", "74112200", "74112900", "74121000", "74122000", "74130000",
    "74151000", "74152100", "74152900", "74153300", "74153900", "74181000", "74182000", "74192000",
    "74198000",
    "75011000", "75012000", "75021000", "75022000", "75030000", "75040000", "75051100", "75051200",
    "75052100", "75052200", "75061000", "75062000", "75071100", "75071200", "75072000", "75081000",
    "75089010", "75089090",
    "76011000", "76012000", "76020010", "76020090", "76031000", "76032000", "76041000", "76042100",
    "76042900", "76051100", "76051900", "76052100", "76052900", "76061100", "76061200", "76069100",
    "76069200", "76071100", "76071900", "76072000", "76081000", "76082000", "76090000", "76101010",
    "76101090", "76109000", "76110000", "76121000", "76129000", "76130000", "76141000", "76149000",
    "76151010", "76151020", "76151090", "76152000", "76161000", "76169100", "76169900",
    "78011000", "78019100", "78019900", "78020000", "78041100", "78041900", "78042000", "78060000",
    "79011100", "79011200", "79012000", "79020000", "79031000", "79039000", "79040000", "79050000",
    "79070010", "79070090",
    "80011000", "80012000", "80020000", "80030000", "80070010", "80070090",
    "81011000", "81019400", "81019600", "81019700", "81019900", "81021000", "81029400", "81029500",
    "81029600", "81029700", "81029900", "81032000", "81033000", "81039100", "81039900", "81041100",
    "81041900", "81042000", "81043000", "81049000", "81052000", "81053000", "81059000", "81061000",
    "81069000", "81082000", "81083000", "81089000", "81092100", "81092900", "81093100", "81093900",
    "81099100", "81099900", "81101000", "81102000", "81109000", "81110000", "81121200", "81121300",
    "81121900", "81122100", "81122200", "81122900", "81123100", "81123900", "81124100", "81124900",
    "81125100", "81125200", "81125900", "81126100", "81126900", "81129200", "81129900", "81130000",
    "82011000", "82013000", "82014000", "82015000", "82016000", "82019000", "82021000", "82022000",
    "82023100", "82023900", "82024000", "82029100", "82029900", "82031000", "82032000", "82033000",
    "82034000", "82041100", "82041200", "82042000", "82051000", "82052000", "82053000", "82054000",
    "82055100", "82055900", "82056000", "82057000", "82059000", "82060000", "82071300", "82071900",
    "82072000", "82073000", "82074000", "82075000", "82076000", "82077000", "82078000", "82079000",
    "82081000", "82082000", "82083000", "82084000", "82089000", "82090000", "82100000", "82111000",
    "82119100", "82119200", "82119300", "82119400", "82119500", "82121000", "82122000", "82129000",
    "82130000", "82141000", "82142000", "82149000", "82151000", "82152000", "82159100", "82159900",
    "83011000", "83012000", "83013000", "83014000", "83015000", "83016000", "83017000", "83021000",
    "83022000", "83023000", "83024110", "83024190", "83024210", "83024290", "83024910", "83024990",
    "83025000", "83026000", "83030000", "83040000", "83051000", "83052000", "83059000", "83061000",
    "83062100", "83062900", "83063000", "83071000", "83079000", "83081000", "83082000", "83089000",
    "83091000", "83099000", "83100000", "83111000", "83112000", "83113000", "83119000"]).map (fun code => (code, 10)) ++
  ["30021200", "30021300", "30021400", "30021500", "30024100", "30024200", "30024900", "30025100", "30025900", "30029000",
   "30031000", "30032000", "30033100", "30033900", "30034100", "30034200", "30034300", "30034900", "30036000", "30039000",
   "30041000", "30042000", "30043100", "30043200", "30043900", "30044100", "30044200", "30044300", "30044900", "30045000",
   "30046000", "30049000", "30051000", "30059000", "30061000", "30063000", "30064000", "30065000", "30066000", "30067000",
   "30069100", "30069200", "30069300", "54041110", "54050010", "63049110", "63049210", "63049310", "63049910", "64021910", "64021920", "64031910", "64031920", "64041120", "64041910", "95071000", "95072000", "95073000", "95079010", "95079090", "96190000", "93040010", "93040020", "93059910", "93059920"].map (fun code => (code, 0)) ++ machineryValueTariffItems ++ transportValueTariffItems ++ vesselValueTariffItems ++ instrumentValueTariffItems ++ aquaticValueTariffItems ++ earlyValueTariffItems

def valueTariffCode (raw : String) : String :=
  let code := (hsNormalize raw).getD ""
  (valueTariffHeadings.find? (fun heading => code == heading ++ "00" || code == heading ++ "0000")).getD code

def valueTariffRate (facts : CustomsX) : Option Int :=
  let code := valueTariffCode facts.hsRaw.text
  (valueTariffItems.find? (fun item => item.1 == code)).map (·.2)

def machineryUnprintedExcise : List String := ["84423000", "84424000", "84425000", "84701000", "84871000", "84879000"]

def machineryProhibitedItems : List String := ["84011000", "84012000", "84013000", "84014000"]

def cabinetFreeTariffItems : List String :=
  ["93011000", "93012000", "93019000", "93020000", "93031000", "93032000", "93033000", "93039000", "93040090",
   "93051000", "93052000", "93059100", "93059990", "93062100", "93062900", "93063000", "93069000", "93070000"]

def aquaticMassExciseItems : List String := ["03089010", "03089020"]

def valueTariffExcise (extra : SpendX) (facts : CustomsX) (exempt : Bool) : Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  let code := valueTariffCode facts.hsRaw.text
  if exempt || (domestic && !extra.imported) then .ok none
  else if aquaticMassExciseItems.contains code then
    if domestic then .error "import declaration and domestic origin require clarification"
    else if !extra.imported && facts.origin == TaxKernel.Global.OriginIn.absent then .error "declare whether this is a chargeable import"
    else if facts.customsValue < 0 then .error "Chapter 03 customs value required"
    else if extra.massG ≤ 0 then .error "Chapter 03 mass in grams required"
    else
      let due := max (divR .down (facts.customsValue * 10) 100) (divR .down (extra.massG * 30) 1000)
      let citation := "Customs Tariff Act 2014 ss. 5-6, Schedule 1 tariff item " ++ volumeItem code
      .ok (some (facts.customsValue, due, citation ++ " (greater of 10 % of customs value or $30 per kg)"))
  else if machineryUnprintedExcise.contains code then .error "Chapter 84 import excise rate not printed"
  else if (valueTariffRate facts).isSome || machineryProhibitedItems.contains code || cabinetFreeTariffItems.contains code ||
    [perfumeryVolumeItem, perfumeryUnresolvedItem].contains code || approvalTariffItems.contains code then .ok none
  else if code == miscChemicalUnresolvedItem then .error "3824.89.00 excise rate placement unresolved"
  else .error s!"exact supported Chapter {tariffChapter facts} tariff item required"

def isEnergyChapter (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "27"

def energyItems : List String :=
  ["27011100", "27011200", "27011900", "27012000", "27021000", "27022000", "27030000", "27040000",
   "27050000", "27060000", "27071000", "27072000", "27073000", "27074000", "27075000", "27079100",
   "27079900", "27081000", "27082000", "27090000", "27101910", "27101920", "27101930", "27101940",
   "27101950", "27101960", "27101970", "27101980", "27101990", "27102000", "27109100", "27109910",
   "27109990", "27111100", "27111200", "27111300", "27111400", "27111900", "27112100", "27112900",
   "27121000", "27122000", "27129000", "27131100", "27131200", "27132000", "27139000", "27141000",
   "27149000", "27150000", "27160000"]

def energyExcise (line : Spend) (extra : SpendX) (facts : CustomsX) (exempt : Bool) : Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) || energyItems.contains ((facts.hsRaw.code?).getD "") then .ok none
  else if (facts.hsRaw.digits).startsWith "2710" then fuelExcise line extra facts exempt
  else .error "exact supported Chapter 27 tariff item required"

def preparedFoodValueItems : List (String × Int) :=
  ["21011100", "21011200", "21012000", "21013000", "21021000", "21022000", "21023000",
   "21031000", "21032000", "21033000", "21039000", "21041000", "21042000", "21069000"].map (fun code => (code, 10)) ++
  [("21050000", 50), ("21061000", 50)]

def preparedFoodVolumeItems : List (String × Int × String) :=
  [("21069011", 828, "$8.28"), ("21069012", 924, "$9.24"), ("21069013", 1212, "$12.12")]

def preparedFoodExcise (extra : SpendX) (facts : CustomsX) (exempt : Bool) : Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  let code := (facts.hsRaw.code?).getD ""
  if exempt || (domestic && !extra.imported) || preparedFoodValueItems.any (fun item => item.1 == code) ||
    preparedFoodVolumeItems.any (fun item => item.1 == code) then .ok none
  else .error "exact supported Chapter 21 tariff item required"

def produceValueItems : List (String × Int) :=
  ["20011000", "20019000", "20021000", "20029000", "20031000", "20039000", "20041000", "20049000",
   "20051000", "20052000", "20054000", "20055100", "20055900", "20056000", "20057000", "20058000",
   "20059100", "20059900", "20060000", "20081190", "20081900", "20082000", "20083000", "20084000",
   "20085000", "20086000", "20087000", "20088000", "20089100", "20089300", "20089700", "20089900",
   "20091100", "20091200", "20092100", "20093100", "20094100", "20095000", "20096100", "20097100",
   "20098100", "20098910", "20098990"].map (fun code => (code, 10)) ++
  ["20071000", "20079100", "20079900", "20081110"].map (fun code => (code, 50))

def juiceVolumeItems : List String := ["20091900", "20092900", "20093900", "20094900", "20096900", "20097900"]

def mixedJuiceItem : String := "20099000"

def produceExcise (line : Spend) (extra : SpendX) (facts : CustomsX) (exempt : Bool) : Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  let code := (facts.hsRaw.code?).getD ""
  if juiceVolumeItems.contains code || produceValueItems.any (fun item => item.1 == code) then .ok none
  else if code != mixedJuiceItem then .error "exact supported Chapter 20 tariff item required"
  else if domestic then .error "import declaration and domestic origin require clarification"
  else if !extra.imported then .error "declare whether this is a chargeable import"
  else if facts.customsValue < 0 then .error "2009.90.00 customs value required"
  else if line.quantity ≤ 0 then .error "2009.90.00 volume required"
  else
    let due := max (divR .down (line.quantity * 60) 100000) (divR .down (facts.customsValue * 50) 100)
    .ok (some (facts.customsValue, due, "Customs Tariff Act 2014 ss. 5-6, Schedule 1 tariff item 2009.90.00 (greater of $0.60 per litre or 50 % of customs value)"))

def cerealItems : List (String × Int) :=
  [("19011000", 10), ("19012000", 10), ("19019000", 10), ("19021100", 10), ("19021900", 10),
   ("19022000", 10), ("19023000", 10), ("19024000", 10), ("19030000", 10), ("19041000", 10),
   ("19042000", 10), ("19043000", 10), ("19049000", 0), ("19051000", 10), ("19052000", 10),
   ("19053100", 50), ("19053210", 0), ("19053290", 0), ("19054000", 10), ("19059000", 10), ("19059020", 50)]

def cerealDutyRate (facts : CustomsX) : Option Int :=
  let code := (facts.hsRaw.code?).getD ""
  (cerealItems.find? (fun item => item.1 == code)).map (·.2)

def cerealExcise (extra : SpendX) (facts : CustomsX) (exempt : Bool) : Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  match cerealDutyRate facts with
  | none => .error "exact supported Chapter 19 tariff item required"
  | some rate =>
    if rate != 0 then .ok none
    else if domestic then .error "import declaration and domestic origin require clarification"
    else if !extra.imported then .error "declare whether this is a chargeable import"
    else if facts.customsValue < 0 then .error "Chapter 19 customs value required"
    else
      let code := (facts.hsRaw.code?).getD ""
      let citation := "Customs Tariff Act 2014 ss. 5-6, Schedule 1 tariff item " ++ volumeItem code ++ " (50 % of customs value)"
      .ok (some (facts.customsValue, divR .down (facts.customsValue * 50) 100, citation))

def isOtherTobaccoHeading (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "2403"

def isRawTobaccoOrCigaretteHeading (facts : CustomsX) : Bool :=
  ["2401", "2402"].any fun heading => (facts.hsRaw.digits).startsWith heading

def rawTobaccoItems : List String := ["24011000", "24012000", "24013000"]

def rawTobaccoOrCigaretteExcise (line : Spend) (extra : SpendX) (facts : CustomsX) (exempt : Bool) :
    Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  let code := (facts.hsRaw.code?).getD ""
  let byMass := rawTobaccoItems.contains code || code == "24021000"
  if !byMass && !["24022000", "24029000"].contains code then .error "exact supported 2401 or 2402 tariff item required"
  else if domestic then .error "import declaration and domestic origin require clarification"
  else if !extra.imported then .error "declare whether this is a chargeable import"
  else
    let citation := "Customs Tariff Act 2014 s. 6, Schedule 1 tariff item " ++ volumeItem code
    if byMass then
      if extra.massG ≤ 0 then .error "2401/2402 mass in grams required"
      else .ok (some (line.amount, divR .down (extra.massG * 39040) 100000, citation ++ " ($390.40 per kg)"))
    else if line.quantity ≤ 0 ∨ line.quantity % 1000 ≠ 0 then .error "2402 positive whole stick count required"
    else .ok (some (line.amount, divR .down (line.quantity * 45) 100000, citation ++ " ($0.45 per stick)"))

def isNicotineHeading (facts : CustomsX) : Bool := (facts.hsRaw.digits).startsWith "2404"

def nicotineItems : List (String × Int) :=
  ["11", "12", "19", "91", "92", "99"].flatMap fun subheading =>
    [("10", 18), ("20", 35), ("30", 55), ("40", 65), ("50", 75), ("90", 85)].map fun (suffix, rate) =>
      ("2404" ++ subheading ++ suffix, rate)

def nicotineExcise (line : Spend) (extra : SpendX) (facts : CustomsX) (exempt : Bool) :
    Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  let code := (facts.hsRaw.code?).getD ""
  match nicotineItems.find? (fun item => item.1 == code) with
  | none => .error "exact supported 2404 tariff item required"
  | some (_, rate) =>
    if domestic then .error "import declaration and domestic origin require clarification"
    else if !extra.imported then .error "declare whether this is a chargeable import"
    else if line.quantity ≤ 0 ∨ line.quantity % 1000 ≠ 0 then .error "2404 positive whole-unit count required"
    else
      let citation := "Customs Tariff Act 2014 s. 6, Schedule 1 tariff item " ++ volumeItem code ++ s!" (${rate}.00 per unit)"
      .ok (some (line.amount, (line.quantity / 1000) * rate, citation))

def otherTobaccoItems : List String :=
  ["24031100", "24031910", "24031920", "24031930", "24031940", "24031990",
   "24039100", "24039910", "24039920", "24039990"]

def otherTobaccoExcise (line : Spend) (extra : SpendX) (facts : CustomsX) (exempt : Bool) :
    Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  let code := (facts.hsRaw.code?).getD ""
  if !otherTobaccoItems.contains code then .error "exact supported 2403 tariff item required"
  else if domestic then .error "import declaration and domestic origin require clarification"
  else if !extra.imported then .error "declare whether this is a chargeable import"
  else if extra.massG ≤ 0 then .error "2403 mass in grams required"
  else
    let citation := "Customs Tariff Act 2014 s. 6, Schedule 1 tariff item " ++ volumeItem code ++ " ($390.40 per kg)"
    .ok (some (line.amount, divR .down (extra.massG * 39040) 100000, citation))

def nonAlcoholicExcise (line : Spend) (extra : SpendX) (facts : CustomsX) (exempt : Bool) :
    Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  let code := (facts.hsRaw.code?).getD ""
  if ["22029100", "22029900"].contains code then .ok none
  else if !["22021010", "22021090"].contains code then .error "exact supported 2202 tariff item required"
  else if domestic then .error "import declaration and domestic origin require clarification"
  else if !extra.imported then .error "declare whether this is a chargeable import"
  else if facts.customsValue < 0 then .error "2202 customs value required"
  else
    let basis := "Customs Tariff Act 2014 ss. 5-6, Schedule 1 tariff item " ++ volumeItem code
    if code == "22021010" then
      .ok (some (facts.customsValue, divR .down (facts.customsValue * 10) 100, basis ++ " (10 % of customs value)"))
    else if line.quantity ≤ 0 then .error "2202 volume required"
    else
      let byValue := divR .down (facts.customsValue * 60) 100
      let byVolume := divR .down (line.quantity * 60) 100000
      .ok (some (facts.customsValue, max byValue byVolume, basis ++ " (greater of $0.60 per litre or 60 % of customs value)"))

def additionalVolumeRates : List (String × Int × String) :=
  [("22051010", 965, "$9.65"), ("22051020", 1088, "$10.88"), ("22051030", 1175, "$11.75"),
   ("22059010", 1000, "$10.00"), ("22059020", 1140, "$11.40"), ("22059030", 1200, "$12.00"),
   ("22060010", 65, "$0.65"), ("22060020", 940, "$9.40"), ("22060030", 1400, "$14.00"),
   ("22071000", 2800, "$28.00"), ("22072000", 2800, "$28.00")]

def volumeRatesWithHeadingDuty : List (String × Int × String) :=
  [("22030010", 480, "$4.80"), ("22030020", 520, "$5.20"), ("22030030", 590, "$5.90"),
   ("22082010", 940, "$9.40"), ("22082020", 1400, "$14.00"), ("22082030", 1340, "$13.40"),
   ("22083010", 940, "$9.40"), ("22083020", 1400, "$14.00"), ("22083030", 1340, "$13.40"), ("22083040", 2670, "$26.70"),
   ("22084010", 940, "$9.40"), ("22084020", 1400, "$14.00"), ("22084030", 1340, "$13.40"), ("22084040", 2730, "$27.30"),
   ("22085010", 950, "$9.50"), ("22085020", 1030, "$10.30"), ("22085030", 1340, "$13.40"), ("22085040", 2670, "$26.70"),
   ("22086010", 1030, "$10.30"), ("22086020", 1340, "$13.40"), ("22086030", 2670, "$26.70"), ("22086040", 2670, "$26.70"),
   ("22087010", 1000, "$10.00"), ("22087020", 1100, "$11.00"), ("22087030", 1400, "$14.00"), ("22087040", 2700, "$27.00"),
   ("22089010", 1000, "$10.00"), ("22089020", 1100, "$11.00"), ("22089030", 1400, "$14.00"), ("22089040", 2700, "$27.00")]

def volumeRate (code : String) : Option (Int × String) :=
  if code == "22041000" then some (1000, "$10.00")
  else if ["220421", "220422", "220429", "220430"].contains (String.ofList (code.toList.take 6)) then
    match String.ofList (code.toList.drop 6) with
    | "10" => some (900, "$9.00")
    | "20" => some (950, "$9.50")
    | "30" => some (1050, "$10.50")
    | _ => none
  else
    let rates := if ["2203", "2208"].any (fun heading => code.startsWith heading) then volumeRatesWithHeadingDuty else additionalVolumeRates
    (rates.find? (fun entry => entry.1 == code)).map (·.2)

def volumeExcise (line : Spend) (extra : SpendX) (facts : CustomsX) (exempt : Bool) (kind : String) :
    Except String (Option (Int × Int × String)) :=
  let domestic := (facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin.isOneOf [TaxKernel.Global.Iso3166.NR])
  if exempt || (domestic && !extra.imported) then .ok none else
  let code := (facts.hsRaw.code?).getD ""
  match volumeRate code with
  | none => .error ("exact supported " ++ kind ++ " tariff item required")
  | some (rate, amount) =>
    if domestic then .error "import declaration and domestic origin require clarification"
    else if !extra.imported then .error "declare whether this is a chargeable import"
    else if line.quantity ≤ 0 then .error (kind ++ " volume required")
    else
      let citation := "Customs Tariff Act 2014 s. 6, Schedule 1 tariff item " ++ volumeItem code ++ " (" ++ amount ++ " per litre)"
      .ok (some (line.amount, divR .down (line.quantity * rate) 100000, citation))

def exciseLines (global : CanonGlobal) : List (Spend × Nat × Except String (Option (Int × Int × String))) :=
  let jsonLines := (TaxKernel.K.«consumption».arr global.raw).toList
  (consumptionC global).zipIdx.map fun ((line, extra, facts), index) =>
    let exempt := TaxKernel.K.«exciseExempt».bool (jsonLines.getD index Lean.Json.null) false
    let heading := classifiedVolumeHeading line facts
    let outcome := if isNonAlcoholicHeading facts then nonAlcoholicExcise line extra facts exempt
      else if isPlainLiquidHeading facts then plainLiquidExcise extra facts exempt
      else if isSugarChapter facts then sugarExcise extra facts exempt
      else if isCocoaChapter facts then cocoaExcise extra facts exempt
      else if isCerealChapter facts then cerealExcise extra facts exempt
      else if isProduceChapter facts then produceExcise line extra facts exempt
      else if isPreparedFoodChapter facts then preparedFoodExcise extra facts exempt
      else if isFodderChapter facts then fodderExcise extra facts exempt
      else if isValueTariffChapter facts then valueTariffExcise extra facts exempt
      else if isEnergyChapter facts then energyExcise line extra facts exempt
      else if isRawTobaccoOrCigaretteHeading facts then rawTobaccoOrCigaretteExcise line extra facts exempt
      else if isOtherTobaccoHeading facts then otherTobaccoExcise line extra facts exempt
      else if isNicotineHeading facts then nicotineExcise line extra facts exempt
      else if heading.isSome || hasWineCode line facts then volumeExcise line extra facts exempt (heading.getD "wine")
      else if hasFuelCode line facts then fuelExcise line extra facts exempt
      else .ok ((exciseOn line).map fun (due, statute) => (line.amount, due, statute))
    (line, index, outcome)

def exciseCharges (global : CanonGlobal) : List Charge :=
  (exciseLines global).filterMap fun (line, index, outcome) => match outcome with
    | .ok (some (base, due, statute)) => some (charge .excise "Import excise" base id (fun _ => due)
        (event := s!"line {index + 1} ({line.good.name})") (bearer := .consumer) (statute := statute))
    | _ => none

def classifiedExciseUnknown (global : CanonGlobal) : List String :=
  (exciseLines global).filterMap fun (line, index, outcome) => match outcome with
    | .error why => some s!"5121 Import excise: line {index + 1} ({line.good.name}): {why} (grade C)"
    | _ => none

def plantMassDutyTerms (code : String) : Option (Int × String) :=
  match code with
  | "12119010" => some (1400, "$14.00")
  | "12119020" => some (1400, "$14.00")
  | "12119030" => some (1210, "$12.10")
  | _ => none

/-- Customs Tariff Act 2014 Schedule 1 (reprint 14 June 2024), import duty column, headings read. -/
def nrTariff : TariffRule :=
  { name := "Import duty (Customs Tariff Act 2014)", country := (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.NR),
    lines := (rawTobaccoItems ++ otherTobaccoItems).map (fun code => { hs := code, statute := volumeItem code ++ " (0 %, RONLAW Service 6)" }) ++
      (sugarItems.filter (fun code => !code.startsWith "1701")).map
        (fun code => { hs := code, statute := volumeItem code ++ " (0 %, RONLAW Service 6)" }) ++
      cocoaItems.map (fun (code, _) => { hs := code, statute := cocoaItem code ++ " (0 %, RONLAW Service 6)" }) ++
      cerealItems.map (fun (code, rate) => { hs := code, adValoremBp := rate * 100, statute := volumeItem code ++ s!" ({rate} %, RONLAW Service 6)" }) ++
      produceValueItems.map (fun (code, rate) => { hs := code, adValoremBp := rate * 100, statute := volumeItem code ++ s!" ({rate} %, RONLAW Service 6)" }) ++
      juiceVolumeItems.map (fun code => { hs := code, perUnitNum := 60, perUnitDen := 100, statute := volumeItem code ++ " ($0.60 per litre, RONLAW Service 6)" }) ++
      [{ hs := mixedJuiceItem, statute := "2009.90.00 (0 %, RONLAW Service 6)" }] ++
      preparedFoodValueItems.map (fun (code, rate) => { hs := code, adValoremBp := rate * 100, statute := volumeItem code ++ s!" ({rate} %, RONLAW Service 6)" }) ++
      preparedFoodVolumeItems.map (fun (code, cents, rate) => { hs := code, perUnitNum := cents, perUnitDen := 100, statute := volumeItem code ++ s!" ({rate} per litre, RONLAW Service 6)" }) ++
      fodderItems.map (fun code => { hs := code, adValoremBp := 1000, statute := (if code == "2308" then code else volumeItem code) ++ " (10 %, RONLAW Service 6)" }) ++
      valueTariffItems.map (fun (code, rate) =>
        match plantMassDutyTerms code with
        | some (cents, amount) =>
          { hs := code, adValoremBp := rate * 100, perKgNum := cents, perKgDen := 100, higherOf := true,
            statute := volumeItem code ++ s!" ({rate} %, or {amount} per kg whichever is higher, RONLAW Service 6)" }
        | none =>
          { hs := code, adValoremBp := rate * 100,
            statute := (if code.length == 4 then code else volumeItem code) ++ s!" ({rate} %, RONLAW Service 6)" }) ++
      [{ hs := perfumeryVolumeItem, perUnitNum := 1212, perUnitDen := 100, statute := "3302.90.13 ($12.12 per litre, RONLAW Service 6)" }] ++
      energyItems.map (fun code => { hs := code, adValoremBp := 1000, statute := volumeItem code ++ " (10 %, RONLAW Service 6)" }) ++
      plainLiquidItems.map (fun code => { hs := code, statute := volumeItem code ++ " (0 %, RONLAW Service 6)" }) ++
      nicotineItems.filterMap (fun (code, _) => if code == "24041210" then none else
        some { hs := code, statute := volumeItem code ++ " (0 %, RONLAW Service 6)" }) ++
      [{ hs := "1701", statute := "1701 (0 %)" },
      { hs := "22021010", statute := "2202.10.10 (0 %, RONLAW Service 6)" },
      { hs := "22021090", statute := "2202.10.90 (0 %, RONLAW Service 6)" },
      { hs := "22029100", perUnitNum := 340, perUnitDen := 100, statute := "2202.91.00 ($3.40 per litre, RONLAW Service 6)" },
      { hs := "22029900", perUnitNum := 340, perUnitDen := 100, statute := "2202.99.00 ($3.40 per litre, RONLAW Service 6)" },
      { hs := "2203", statute := "2203 (0 %)" }, { hs := "2204", statute := "2204 (0 %)" }, { hs := "2208", statute := "2208 (0 %)" },
      { hs := "2402", statute := "2402 (0 %)" }, { hs := "27101210", statute := "2710.12.10 (0 %)" },
      { hs := "27101220", statute := "2710.12.20 (0 %)" }, { hs := "27101230", statute := "2710.12.30 (0 %)" },
      { hs := "27101240", statute := "2710.12.40 White spirit (benzene), import duty 0 %" },
      { hs := "27101250", statute := "2710.12.50 Aviation gasoline, import duty 0 %" },
      { hs := "27101260", statute := "2710.12.60 Jet-A1, import duty 0 %" },
      { hs := "27101270", adValoremBp := 1000, statute := "2710.12.70 Kerosene, household, import duty 10 %" },
      { hs := "27101280", adValoremBp := 1000, statute := "2710.12.80 Residual fuel (Marine), import duty 10 %" },
      { hs := "27101290", adValoremBp := 1000, statute := "2710.12.90 Other, import duty 10 %" }] ++
      additionalVolumeRates.map (fun (code, _, _) => { hs := code, statute := volumeItem code ++ " (0 %, RONLAW Service 6)" }),
    statute := "Customs Tariff Act 2014 Schedule 1 (reprint 14 June 2024), import duty column" }

def nrDutyOutcome (g : CanonGlobal) (line : Spend) (extra : SpendX) (facts : CustomsX) : CustomsOutcome :=
  let outcome := nrTariff.outcome g line extra facts
  if isPlainLiquidHeading facts then
    match outcome with
    | .due _ _ citation =>
      if exactPlainLiquid facts then .due (max 0 facts.customsValue) 0 citation
      else .unknown "exact supported 2201 or 2209 tariff item required"
    | _ => outcome
  else if isFodderChapter facts then
    match outcome with
    | .due _ _ _ =>
      if !fodderItems.contains (fodderCode facts.hsRaw.text) then .unknown "exact supported Chapter 23 tariff item required"
      else if facts.customsValue < 0 then .unknown "Chapter 23 customs value required" else outcome
    | _ => outcome
  else if isValueTariffChapter facts then
    let code := valueTariffCode facts.hsRaw.text
    match outcome with
    | .due _ due citation =>
      if code == perfumeryVolumeItem then
        if line.abvBp > 0 && line.abvBp <= 1400 then .unknown "3302.90.13 requires declared classification above 14 % alcohol"
        else .due line.quantity due citation
      else
        match valueTariffRate facts with
        | none => .unknown s!"exact supported Chapter {tariffChapter facts} tariff item required"
        | some rate =>
          if rate == 0 then .due (max 0 facts.customsValue) 0 citation
          else if facts.customsValue < 0 then .unknown s!"Chapter {tariffChapter facts} customs value required"
          else if extra.massG ≤ 0 && (plantMassDutyTerms code).isSome then
            .unknown "Chapter 12 mass in grams required"
          else outcome
    | .unknown why =>
      if !why.startsWith "no tariff line" then outcome
      else if code == perfumeryUnresolvedItem then .unknown "3302.90.12 alcoholic-strength wording unresolved"
      else if approvalTariffItems.contains code then .unknown "Ministerial approval; no duty rate specified"
      else if code == miscChemicalUnresolvedItem then .unknown "3824.89.00 import duty rate placement unresolved"
      else if machineryProhibitedItems.contains code then .unknown "Schedule 1 records Prohibit; no import duty rate specified"
      else if ["89061000", "89069000"].contains code then .unknown "Cabinet approval condition not modelled"
      else if cabinetFreeTariffItems.contains code then .unknown "Cabinet approval; no import duty rate specified"
      else outcome
    | _ => outcome
  else if isEnergyChapter facts then
    match outcome with
    | .due _ _ _ =>
      let code := (facts.hsRaw.code?).getD ""
      if code.length != 8 then .unknown "exact supported Chapter 27 tariff item required"
      else if (energyItems.contains code || ["27101270", "27101280", "27101290"].contains code) && facts.customsValue < 0 then
        .unknown "Chapter 27 customs value required" else outcome
    | _ => outcome
  else if isPreparedFoodChapter facts then
    match outcome with
    | .due _ due citation =>
      let code := (facts.hsRaw.code?).getD ""
      if preparedFoodVolumeItems.any (fun item => item.1 == code) then .due line.quantity due citation
      else if preparedFoodValueItems.any (fun item => item.1 == code) then
        if facts.customsValue < 0 then .unknown "Chapter 21 customs value required" else outcome
      else .unknown "exact supported Chapter 21 tariff item required"
    | _ => outcome
  else if isProduceChapter facts then
    match outcome with
    | .due _ due citation =>
      let code := (facts.hsRaw.code?).getD ""
      if juiceVolumeItems.contains code then .due line.quantity due citation
      else if code == mixedJuiceItem then .due (max 0 facts.customsValue) 0 citation
      else if produceValueItems.any (fun item => item.1 == code) then
        if facts.customsValue < 0 then .unknown "Chapter 20 customs value required" else outcome
      else .unknown "exact supported Chapter 20 tariff item required"
    | _ => outcome
  else if !isCerealChapter facts then outcome else
  match outcome with
  | .due base due citation =>
    match cerealDutyRate facts with
    | none => .unknown "exact supported Chapter 19 tariff item required"
    | some rate =>
      if facts.customsValue >= 0 then .due base due citation
      else if rate == 0 then .due 0 0 citation
      else .unknown "Chapter 19 customs value required"
  | _ => outcome

def nrDutyLines (g : CanonGlobal) : List (Spend × Nat × CustomsOutcome) :=
  (consumptionC g).zipIdx.map fun ((line, extra, facts), index) => (line, index, nrDutyOutcome g line extra facts)

def nrDutyCharges (g : CanonGlobal) : List Charge :=
  (nrDutyLines g).filterMap fun (line, index, outcome) => match outcome with
    | .due base due citation => some (charge nrTariff.oecd nrTariff.name base pos (fun _ => due)
        (event := s!"line {index + 1} ({line.good.name})") (level := nrTariff.level) (bearer := .consumer) (statute := citation))
    | _ => none

def nrDutyUnknown (g : CanonGlobal) : List String :=
  (nrDutyLines g).filterMap fun (line, index, outcome) => match outcome with
    | .unknown why => some s!"{nrTariff.oecd.code} {nrTariff.name}: line {index + 1} ({line.good.name}): {why} (grade C)"
    | _ => none

def families : List Family :=
  [{ name := "5121 import excise (Customs Tariff Act 2014)", covers := [.excise],
     run := fun _ g _ => exciseCharges g },
   { name := "5123 customs import duty (Customs Tariff Act 2014)", covers := [nrTariff.oecd], run := fun _ g _ => nrDutyCharges g }]

def absent : List Absent :=
  [{ oecd := .vat, why := "no VAT or GST statute among the Laws of Nauru (registry 2026-11-21); revenue comes from the Employment and Services Tax Act 2014 and customs duties" }]

def notes : List String := ["NR 5121: Customs Tariff Act 2014 Schedule 1 import excise (reprint 2024-06-14), lexifina/nauru-law"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let legacy := (consumptionC g).filter (fun (line, _, facts) =>
    !isNonAlcoholicHeading facts && !isPlainLiquidHeading facts && !isOtherTobaccoHeading facts && !isNicotineHeading facts &&
      !isRawTobaccoOrCigaretteHeading facts && !isSugarChapter facts && !isCocoaChapter facts &&
      !isCerealChapter facts && !isProduceChapter facts && !isPreparedFoodChapter facts && !isFodderChapter facts &&
      !isValueTariffChapter facts && !isEnergyChapter facts && (classifiedVolumeHeading line facts).isNone)
  nrDutyUnknown g ++ classifiedExciseUnknown g
  ++ (if legacy.any (fun (line, _, _) => line.good == .spirits) then ["5121 import excise on spirits (Schedule 1 heading 22.08): the rate depends on the kind of spirit, not in the input: not booked (grade C)"] else [])
  ++ (if legacy.any (fun (line, _, facts) => !hasFuelCode line facts && !hasWineCode line facts && [Good.cigarettes, .beer, .wine, .petrol, .diesel].contains line.good && (exciseOn line).isNone) then ["5121 import excise: a line without its quantity (or strength): not booked (grade C)"] else [])
  ++ (if legacy.any (fun (line, _, _) => line.good == .tobaccoOther) then ["5121 import excise on other tobacco ($390.40 a kg): the basket line has no mass: not booked (grade C)"] else [])
  ++ (if (consumptionC g).any (fun (line, _, facts) => line.good == .wine && facts.hsRaw == TaxKernel.Global.HsIn.absent) then ["5121 import excise: wine taken as still wine in containers of 2 litres or less (2204.21)"] else [])
  ++ (if legacy.any (fun (line, _, _) => line.good == .food || line.good == .nonAlcoholic) then ["5121 import excise on sugar and confectionery (50 %) and sweetened drinks ($0.60 a litre or 60 %): inside mixed basket classes: not booked"] else [])

-- 20 sticks: $9
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseOn { good := .cigarettes, amount := 30, quantity := 20000 }).map (·.1) == some 9
-- 10 litres of 5 % beer: $59
#guard (exciseOn { good := .beer, amount := 120, quantity := 10000, abvBp := 500 }).map (·.1) == some 59
#guard (exciseOn { good := .wine, amount := 40, quantity := 2000, abvBp := 1200 }).map (·.1) == some 19
#guard (exciseOn { good := .petrol, amount := 100, quantity := 50000 }).map (·.1) == some 30
#guard (exciseOn { good := .spirits, amount := 100, quantity := 1000, abvBp := 4000 }).isNone
#guard (nrTariff.charges { id := "t", household := { id := "t" }, consumption := [{ good := .other, amount := 110 }], raw := (Lean.Json.parse "{\"consumption\": [{\"hs\": \"0901.11.10\", \"origin\": \"AU\"}]}").toOption.getD Lean.Json.null }).map (·.due) == [10]
#guard (nrTariff.charges { id := "t", household := { id := "t" }, consumption := [{ good := .other, amount := 110 }], raw := (Lean.Json.parse "{\"consumption\": [{\"hs\": \"0901.11.10\", \"origin\": \"domestic\"}]}").toOption.getD Lean.Json.null }).length == 0
#guard (nrTariff.unknown { id := "t", household := { id := "t" }, consumption := [{ good := .petrol, amount := 110, quantity := 50000 }], raw := (Lean.Json.parse "{\"consumption\": [{\"hs\": \"2710.12\", \"origin\": \"AU\"}]}").toOption.getD Lean.Json.null }).length == 1
#guard absent.length == 1

end NrGlobal.Consumption
