import UsGlobal.Pit
import TaxKernel.Global2

/-!
# United States 2025 (California, City of Los Angeles): sales tax (5112), federal and California excises (5121)

Sources: 26 U.S.C. §§ 4081, 5001, 5041, 5051, 5701 (Cornell LII, current US Code; the rates quoted are
unchanged since 2018 or earlier per each section's amendment notes); CDTFA "California City & County Sales & Use Tax
Rates (effective July 1, 2025)" (archived 2025-07-03) and CDTFA "Tax Rates - Special Taxes and Fees" (archived
2024-07-17), official secondary sources for the state rates.
* **No federal VAT or general sales tax**: Subtitle D of the Internal Revenue Code levies only specific excises.
* **Sales tax, City of Los Angeles 9.750 %** (CDTFA table: state, county, city and district parts together). Food for
  home consumption, prescription medicines, utilities and services are outside or exempt (R&TC §§ 6359, 6369, 6353:
  not read; categories from the structure of the tax on tangible personal property, flagged).
* **Federal**: § 4081 (a) (2) (A) ordinary gasoline "18.3 cents per gallon", aviation gasoline "19.3 cents per gallon", diesel "24.3 cents per gallon", (B) + 0.1 cent
  (LUST); § 5701 (b) (1) cigarettes "$50.33 per thousand"; § 5001 (a) (1) "$13.50 on each proof gallon" (a proof gallon
  is half a gallon of pure alcohol); § 5041 (b) (1) still wine up to 16 % "$1.07 per wine gallon"; § 5051 (a) (1) beer
  "$18 on any barrels … to which clause (i) does not apply" ($16 on a brewer's first 6 million barrels: flagged).
* **California** (CDTFA "Sales Tax Rates for Fuels"): ordinary gasoline $0.596/gallon for 07/2024-06/2025 and
  $0.612/gallon for 07/2025-06/2026; aviation gasoline $0.186 and $0.190; diesel $0.454 and $0.466. The model selects the excise rate by the event date;
  the rate-table periods implement R&TC §§ 7360(d), 60050(c). Cigarettes remain $0.1435/stick ($2.87/pack of 20s);
  beer and wine $0.20, distilled spirits (100 proof or less) $3.30 per wine gallon.
* One US gallon = 3.785411784 litres; a barrel = 31 gallons.

**Customs (kernel 2.8.0 `TariffRule`)**: HTSUS column 1 General rates of the representative goods (USITC 2025 Basic Edition, the same in Revision 32), specific duties per litre / kg / barrel (158.987 l), the Special column's Free treatment for USMCA, CAFTA-DR and the bilateral FTAs. The 2025 Chapter 99 duties (IEEPA, reciprocal, s. 232) depend on the entry date: every foreign-origin line carries a incomplete line.
-/

namespace UsGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon UsGlobal

def vat : Vat :=
  { name := "Sales tax (Los Angeles)", standard := 975,
    classOf := fun gd => match gd with
      | .food | .medicines | .health | .education | .transport | .financial | .insurance | .rent | .water | .electricity | .gas | .communication | .newspapers | .hotels | .heatingOil => .exempt
      | _ => .standard }

def vatStatute : String := "CDTFA rate table eff. 2025-07-01: City of Los Angeles 9.750 %"

/-- Select City of Los Angeles sales tax only for basket lines with that purchase place. -/
def citySalesFamily (f : Family) : Family :=
  { f with run := fun args g prev =>
      let js := match g.raw.getObjValD "consumption" with
        | .arr a => a.toList
        | _ => []
      let lines := if js.length == g.consumption.length then
        ((g.consumption.zip js).filter fun (_, j) => strField j "salesTaxCity" == "Los Angeles").map (·.1)
        else []
      f.run args { g with consumption := lines } prev }

def vatF : Family := citySalesFamily (vatFamily "5112 California sales and use tax" vat vatStatute .salesTax .state)

/-- litres per US gallon × 10^9 -/
def galL : Int := 3785411784

/-- General spirits rate: 26 U.S.C. 5001(a)(1), $13.50 per proof gallon;
5002(a)(10)-(11), a US gallon at 50% ABV. Coefficient scales dollars by 10^9, like galL.
Official text: https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapA-partI-subpartA-sec5001.htm -/
def federal : List ExLine :=
  [{ good := .petrol, name := "Federal excise (gasoline)", num := 184000000, den := galL, statute := "26 U.S.C. § 4081 (a) (2) (A) (i), (B): 18.3 + 0.1 cents per gallon" },
   { good := .diesel, name := "Federal excise (diesel)", num := 244000000, den := galL, statute := "26 U.S.C. § 4081 (a) (2) (A) (iii), (B): 24.3 + 0.1 cents per gallon" },
   { good := .cigarettes, name := "Federal excise (cigarettes)", num := 5033, den := 100000, statute := "26 U.S.C. § 5701 (b) (1): $50.33 per thousand" },
   { good := .spirits, name := "Federal excise (distilled spirits)", num := 13500000000, den := galL / 2, pure := true, statute := "26 U.S.C. § 5001 (a) (1): $13.50 per proof gallon" },
   { good := .wine, name := "Federal excise (wine)", num := 1070000000, den := galL, statute := "26 U.S.C. § 5041 (b) (1): $1.07 per wine gallon (up to 16 %)" },
   { good := .beer, name := "Federal excise (beer)", num := 18000000000, den := 31 * galL, statute := "26 U.S.C. § 5051 (a) (1) (A) (ii): $18 per barrel" }]

def california : List ExLine :=
  [{ good := .petrol, name := "California motor vehicle fuel tax", num := 596000000, den := galL, statute := "CDTFA: $0.596 per gallon from July 1, 2024" },
   { good := .diesel, name := "California diesel fuel tax", num := 454000000, den := galL, statute := "CDTFA: $0.454 per gallon from July 1, 2024" },
   { good := .cigarettes, name := "California cigarette tax", num := 1435, den := 10000, statute := "CDTFA: $0.1435 per cigarette" },
   { good := .spirits, name := "California alcoholic beverage tax (spirits)", num := 3300000000, den := galL, statute := "CDTFA: $3.30 per wine gallon (100 proof or less)" },
   { good := .wine, name := "California alcoholic beverage tax (wine)", num := 200000000, den := galL, statute := "CDTFA: $0.20 per wine gallon" },
   { good := .beer, name := "California alcoholic beverage tax (beer)", num := 200000000, den := galL, statute := "CDTFA: $0.20 per wine gallon" }]

def californiaOther : List ExLine := california.filter fun l => l.good != .petrol && l.good != .diesel

/-- California per-gallon motor-fuel excises; CDTFA's dated table sets each window. -/
def caFuel (petrol diesel : Int) (period : String) : List ExLine :=
  [{ good := .petrol, name := "California motor vehicle fuel tax", num := petrol, den := galL,
     statute := s!"Cal. R&TC § 7360(d); CDTFA Sales Tax Rates for Fuels: {period}" },
   { good := .diesel, name := "California diesel fuel tax", num := diesel, den := galL,
     statute := s!"Cal. R&TC § 60050(c); CDTFA Sales Tax Rates for Fuels: {period}" }]

def caFuel2024_25 : List ExLine := caFuel 596000000 454000000 "07/2024-06/2025, gasoline $0.596 and diesel $0.454 per gallon"
def caFuel2025_26 : List ExLine := caFuel 612000000 466000000 "07/2025-06/2026, gasoline $0.612 and diesel $0.466 per gallon"

/-- Ordinary still wine: 26 U.S.C. 5041(a), (b)(1)-(3).
The exact boundaries are not more than 16%, over 16% through 21%, over 21% through 24%.
Above 24% is classified as distilled spirits by 5041(a), at the general 5001(a)(1) rate.
Official text: https://www.govinfo.gov/link/uscode/26/5041?year=2024
No producer credits under 5041(c) or exempt removals are presumed. -/
def federalWine : List ExciseRule :=
  [{ good := .wine, name := "Federal excise (wine)", perUnitNum := 1070000000,
     perUnitDen := galL, maxAbvBp := 1600,
     statute := "26 U.S.C. § 5041 (b) (1): $1.07 per wine gallon (up to 16 %)" },
   { good := .wine, name := "Federal excise (wine)", perUnitNum := 1570000000,
     perUnitDen := galL, minAbvBp := 1600, maxAbvBp := 2100,
     statute := "26 U.S.C. § 5041(b)(2): $1.57 per wine gallon (over 16% through 21%)" },
   { good := .wine, name := "Federal excise (wine)", perUnitNum := 3150000000,
     perUnitDen := galL, minAbvBp := 2100, maxAbvBp := 2400,
     statute := "26 U.S.C. § 5041(b)(3): $3.15 per wine gallon (over 21% through 24%)" },
   { good := .wine, name := "Federal excise (wine classified as distilled spirits)",
     perUnitNum := 13500000000, perUnitDen := galL / 2, onPureAlcohol := true,
     minAbvBp := 2400,
     statute := "26 U.S.C. § 5041(a): wine above 24% classified as distilled spirits; § 5001(a)(1): $13.50 per proof gallon" }]

/-- Federal tobacco classes whose statutory unit is mass, value, or cigar weight rather than a cigarette stick.
The optional shared `exciseGood` classification is projected to these neutral schedule names by
`ExciseConcepts`; the same rules can also be used directly with `good = other` and `sub`. -/
def federalTobaccoClasses : List ExciseRule :=
  [{ good := .other, sub := "pipeTobacco", name := "Federal excise (pipe tobacco)",
     perKgNum := 283110000, perKgDen := 45359237,
     statute := "26 U.S.C. § 5701(f): $2.8311 per pound" },
   { good := .other, sub := "rollYourOwnTobacco", name := "Federal excise (roll-your-own tobacco)",
     perKgNum := 2478000000, perKgDen := 45359237,
     statute := "26 U.S.C. § 5701(g): $24.78 per pound" },
   { good := .other, sub := "smallCigar", name := "Federal excise (small cigars)",
     perUnitNum := 5033, perUnitDen := 100000,
     statute := "26 U.S.C. § 5701(a)(1): cigars not over 3 pounds per thousand, $50.33 per thousand" },
   { good := .other, sub := "largeCigar", name := "Federal excise (large cigars, ad valorem)",
     adValoremBp := 5275, maxUnitPrice := 4026, priceDen := 5275,
     statute := "26 U.S.C. § 5701(a)(2): cigars over 3 pounds per thousand, 52.75% of sale price, capped at $0.4026 per cigar" },
   { good := .other, sub := "largeCigar", name := "Federal excise (large cigars, statutory cap)",
     perUnitNum := 4026, perUnitDen := 10000, minUnitPrice := 4026, priceDen := 5275,
     statute := "26 U.S.C. § 5701(a)(2): cigars over 3 pounds per thousand, 52.75% of sale price, capped at $0.4026 per cigar" }]

/-- Explicit aviation gasoline needs the separate federal § 4081(a)(2)(A)(ii), (B) rate. -/
def federalAviation : ExLine :=
  { good := .petrol, name := "Federal excise (aviation gasoline)", num := 194000000, den := galL,
    statute := "26 U.S.C. § 4081(a)(2)(A)(ii), (B): aviation gasoline 19.3 cents plus 0.1 cent LUST per gallon" }

/-- Ordinary gasoline excludes the explicitly identified aviation class. -/
def nonAviationGasolineSpends (g : CanonGlobal) : List Spend :=
  let js := (arrField g.raw "consumption").toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (s, j) =>
      !(s.good == .petrol && strField j "sub" == "aviationGasoline")).map (·.1)
  else []

def federalAviationSpends (g : CanonGlobal) : List Spend :=
  let js := (arrField g.raw "consumption").toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (s, j) =>
      s.good == .petrol && strField j "sub" == "aviationGasoline").map (·.1)
  else []

/-- CDTFA's separately published aviation rate for one fiscal period. -/
def caAviationFuel (num : Int) (period : String) : ExLine :=
  { good := .petrol, name := "California aviation gasoline tax", num := num, den := galL,
    statute := s!"Cal. R&TC § 7360(a), (b), (c), (d): subdivisions (b), (c) exclude aviation gasoline; CDTFA Excise Tax Rate for Aviation Gasoline: {period}" }

def caAviation2024_25 : ExLine := caAviationFuel 186000000 "07/2024-06/2025 $0.186 per gallon"
def caAviation2025_26 : ExLine := caAviationFuel 190000000 "07/2025-06/2026 $0.190 per gallon"

/-- A dated state fuel event needs a valid top-level date; an item date cannot select a whole Family.dated version. -/
def californiaFuelDateUnavailable (g : CanonGlobal) : Bool :=
  let d := strField g.raw "date"
  (arrField g.raw "consumption").toList.any fun j =>
    strField j "fuelTaxState" == "CA" &&
    (["terminalRackRemoval", "refineryRackRemoval", "nonBulkStateEntry"] : List String).contains (strField j "fuelTaxEvent") &&
    ((dateKey? d).isNone || (strField j "date" != "" && strField j "date" != d))

/-- California fuel levies need a stated in-state taxable event and a matching transaction date. -/
def californiaFuelSpends (g : CanonGlobal) : List Spend :=
  let js := (arrField g.raw "consumption").toList
  let d := strField g.raw "date"
  if js.length == g.consumption.length && (dateKey? d).isSome then
    ((g.consumption.zip js).filter fun (s, j) =>
      strField j "fuelTaxState" == "CA" &&
      (["terminalRackRemoval", "refineryRackRemoval", "nonBulkStateEntry"] : List String).contains (strField j "fuelTaxEvent") &&
      (strField j "date" == "" || strField j "date" == d) &&
      !(s.good == .petrol && strField j "sub" == "aviationGasoline")).map (·.1)
  else []

def californiaAviationFuelSpends (g : CanonGlobal) : List Spend :=
  let js := (arrField g.raw "consumption").toList
  let d := strField g.raw "date"
  if js.length == g.consumption.length && (dateKey? d).isSome then
    ((g.consumption.zip js).filter fun (s, j) =>
      s.good == .petrol && strField j "sub" == "aviationGasoline" &&
      strField j "fuelTaxState" == "CA" &&
      (["terminalRackRemoval", "refineryRackRemoval", "nonBulkStateEntry"] : List String).contains (strField j "fuelTaxEvent") &&
      (strField j "date" == "" || strField j "date" == d)).map (·.1)
  else []

/-- California beer and wine excise needs an actual in-state sale by a statutory seller. -/
def californiaBeerWineSpends (g : CanonGlobal) : List Spend :=
  let js := (arrField g.raw "consumption").toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (_, j) =>
      strField j "alcoholSaleState" == "CA" &&
      (["manufacturer", "wineGrower", "importer"] : List String).contains (strField j "alcoholSellerRole")).map (·.1)
  else []

/-- The California spirits line uses the ordinary-rate in-state sale with a named seller. -/
def californiaSpiritsSpends (g : CanonGlobal) : List Spend :=
  let js := (arrField g.raw "consumption").toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (_, j) =>
      strField j "alcoholSaleState" == "CA" &&
      (["manufacturer", "distilledSpiritsManufacturerAgent", "brandyManufacturer", "rectifier", "wholesaler"] : List String).contains (strField j "alcoholSellerRole") &&
      0 < intField j "abvBp" && intField j "abvBp" <= 5000).map (·.1)
  else []

/-- California cigarette distribution requires a stated untaxed event in the state. -/
def californiaCigaretteSpends (g : CanonGlobal) : List Spend :=
  let js := (arrField g.raw "consumption").toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (_, j) =>
      strField j "cigaretteDistributionState" == "CA" &&
      (["untaxedSale", "untaxedUse", "untaxedRetailStock"] : List String).contains (strField j "cigaretteDistributionEvent")).map (·.1)
  else []

/-- AS 43.50.090(a)-(b), 43.50.190(a)(3),(b), Alaska state base excise, 2025/2026.
Official copy read 2026-11-28: https://www.akleg.gov/basis/statutes.asp?media=print&type=fetch&secStart=43.50.010&secEnd=43.50.990
SHA256 69b940e55b6a04d975930793e8c4ae2f1474dc22aed3ab4d90299007425a9599.
"38 mills on each cigarette imported or acquired in the state"; "after June 30, 2007, 62 mills";
"in addition to"; "the person who first acquires the cigarettes in this state".
The explicit untaxedSale event denotes a first taxable commercial acquisition, rather than a taxed resale.
Only the base levy is calculated; the scope note leaves other charges and net remittance unresolved. -/
def alaskaCigaretteBase : ExLine :=
  { good := .cigarettes, name := "Alaska cigarette base excise", num := 1, den := 10,
    statute := "Alaska AS 43.50.090(a)-(b), 43.50.190(a)(3),(b): 38 + 62 mills per cigarette after June 30, 2007, unchanged for 2025/2026; first taxable commercial acquisition; base levy before additional charges and remittance adjustments" }

def alaskaCigaretteSpends (g : CanonGlobal) : List Spend :=
  let js := (arrField g.raw "consumption").toList
  let d := strField g.raw "date"
  if js.length == g.consumption.length && (g.year == 2025 || g.year == 2026)
      && (dateKey? d).isSome && d.startsWith s!"{g.year}-" then
    ((g.consumption.zip js).filter fun (s, j) =>
      s.good == .cigarettes && strField j "good" == "cigarettes" &&
      strField j "region" == "AK" && strField j "cigaretteDistributionState" == "AK" &&
      strField j "cigaretteDistributionEvent" == "untaxedSale" &&
      (strField j "date" == "" || strField j "date" == d) &&
      s.quantity >= 0 && s.quantity % 1000 == 0 &&
      strField j "exemption" == "" &&
      (j.getObjValD "firstAcquisition").compress != "false" &&
      (["previouslyTaxed", "personalImport", "federalExempt", "tribalExempt"] : List String).all
        (fun k => (j.getObjValD k).compress != "true")).map (·.1)
  else []

def alaskaCigaretteScope (g : CanonGlobal) : List String :=
  if ((arrField g.raw "consumption").toList).any (fun j =>
      strField j "good" == "cigarettes" &&
      (strField j "region" == "AK" || strField j "cigaretteDistributionState" == "AK")) then
    ["Alaska cigarette excise (incomplete): the base levy requires an explicit untaxedSale first taxable commercial acquisition in Alaska, whole-cigarette quantity and matching date/year. Licensing and approved-product facts are not verified; AS 43.50.200 additional tax, penalties and stamp/remittance adjustments are not computed. Personal imports, exemptions, taxed resales and other events are unresolved; a missing charge is not a zero-liability determination."]
  else []

/-- Alaska state alcoholic beverage excise, AS 43.60.010(a)(3)-(4), 43.60.011,
43.60.020(a)(1),(b), nonindexed rates for 2025 and 2026. Official compiled text read 2026-11-28:
https://www.akleg.gov/basis/statutes.asp?media=print&type=fetch&secStart=43.55.920&secEnd=43.60.050
Held, SHA256
1e0b1f1403b1baf26866cd2620ddf341dc81b5f43c9a945dce6df7c29ec4868a.
Publisher consolidation/version date not stated; capture/read date identifies the text.
The manufacturer/Alaska-sale inputs represent the sent ordinary first taxable sale,
with explicit monthlyClassTotal=true for complete monthly class volumes; explicit contrary facts are excluded. -/
def alaskaAlcoholSpends (g : CanonGlobal) (high : Bool) : List Spend :=
  let js := (arrField g.raw "consumption").toList
  let d := strField g.raw "date"
  if js.length == g.consumption.length && (g.year == 2025 || g.year == 2026)
      && (dateKey? d).isSome && d.startsWith s!"{g.year}-" then
    ((g.consumption.zip js).filter fun (s, j) =>
      (s.good == .wine || s.good == .spirits) &&
      strField j "region" == "AK" && strField j "alcoholSaleState" == "AK" &&
      strField j "alcoholSellerRole" == "manufacturer" &&
      (strField j "date" == "" || strField j "date" == d) && s.quantity >= 0 &&
      0 < intField j "abvBp" && intField j "abvBp" <= 10000 &&
      -- AS43.60.010(a)(3)-(4): "21 percent ... or less" / "more than 21 percent".
      ((intField j "abvBp" > 2100) == high) &&
      !(["cider", "beer", "maltBeverage"] : List String).contains (strField j "sub") &&
      strField j "exemption" == "" &&
      (j.getObjValD "firstTaxableSale").compress != "false" &&
      -- AS43.60.020(a)(1),(b): complete preceding-month class volume must be explicit.
      (j.getObjValD "monthlyClassTotal").compress == "true" &&
      (["previouslyTaxed", "bondedMovement", "bondedWarehouse", "exempt"] : List String).all
        (fun k => (j.getObjValD k).compress != "true")).map (·.1)
  else []

/-- AS43.60.020(a)(1),(b): "total number of gallons, including fractional gallons";
"respective total quantities of the classes". Sum before rounding; quantity is millilitres. -/
def alaskaAlcoholCharges (g : CanonGlobal) : List Charge :=
  ([false, true] : List Bool).filterMap fun high =>
    let spends := alaskaAlcoholSpends g high
    if spends.isEmpty then none else
    let qty := spends.foldl (fun total s => total + s.quantity) (0 : Int)
    -- AS43.60.010(a)(3)-(4): "$2.50 a gallon or fraction of a gallon" / "$12.80 a gallon".
    let centsPerGallon : Int := if high then 1280 else 250
    -- AS43.60.010(a)(3): "$2.50 a gallon or fraction of a gallon", after monthly aggregation.
    let cents := if high then divR .halfUp (qty * centsPerGallon * 1000000) galL
      else centsPerGallon * ((qty * 1000000 + galL - 1) / galL)
    let dollars := divR .halfUp cents 100
    some (charge .excise (if high then "Alaska alcoholic beverage excise (above 21% ABV)"
      else "Alaska alcoholic beverage excise (through 21% ABV)") qty id (fun _ => dollars)
      (event := if high then "monthly alcohol class above 21%" else "monthly alcohol class through 21%")
      (level := .state)
      (statute := s!"Alaska AS43.60.010(a)(3)-(4),43.60.011,43.60.020(a)(1),(b): 2025/2026 ordinary manufacturer Alaska first taxable sale, explicitly confirmed total monthly class volume; through21percent gallon-or-fraction units, above21percent proportional gallons; class tax {cents} cents, nearest integer USD shown; other events and qualifications unresolved"))

def alaskaAlcoholScope (g : CanonGlobal) : List String :=
  if ((arrField g.raw "consumption").toList).any (fun j =>
      (["wine", "spirits"] : List String).contains (strField j "good") &&
      (strField j "region" == "AK" || strField j "alcoholSaleState" == "AK")) then
    ["Alaska alcoholic beverage excise (incomplete): only the ordinary first taxable Alaska sale by an identified manufacturer with ABV and matching date/year is calculated. Numeric amounts require monthlyClassTotal:true confirming complete preceding-month volume for each statutory strength class; absent, false or nonboolean confirmation leaves that class unresolved. Confirmed volumes are aggregated before applying the through-21% gallon-or-fraction ceiling or the above-21% gallon rate. No prior tax or bonded movement is assumed from that event contract; explicit contrary facts are excluded. Licensing, buyer and filer identities are not verified; beer/cider, other sellers, consignment, bonded warehouses, exemptions and other events remain unresolved; a missing charge is not a zero-liability determination."]
  else []

def exciseWith (ca : List ExLine) (aviation : ExLine) : Family :=
  { name := "5121 federal and California excises", covers := [.excise],
    run := fun _ g _ => exciseCharges (federal.filter (fun e => e.good != .wine)) (nonAviationGasolineSpends g)
      ++ exciseCharges [federalAviation] (federalAviationSpends g)
      ++ exciseRuleCharges federalWine g
      ++ exciseRuleCharges federalTobaccoClasses g true
      ++ ((exciseCharges (ca.filter fun e => e.good == .petrol || e.good == .diesel) (californiaFuelSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges [aviation] (californiaAviationFuelSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges (ca.filter fun e => e.good == .wine || e.good == .beer) (californiaBeerWineSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges (ca.filter fun e => e.good == .spirits) (californiaSpiritsSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges (ca.filter fun e => e.good == .cigarettes) (californiaCigaretteSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges [alaskaCigaretteBase] (alaskaCigaretteSpends g)).map fun c => { c with level := .state })
      ++ alaskaAlcoholCharges g }

def exciseF : Family :=
  Family.dated "5121 federal and California excises" [.excise]
    (versions [("2025-01-01", exciseWith (caFuel2024_25 ++ californiaOther) caAviation2024_25),
               ("2025-07-01", exciseWith (caFuel2025_26 ++ californiaOther) caAviation2025_26)])

/-! ## 5123 customs import duties (kernel 2.8.0 `TariffRule`;-11-21) -/

def tariff : TariffRule :=
  { name := "customs duty", country := "US", vatOf := some vat,
    lines := [{ hs := "0207.14", perKgNum := 176, perKgDen := 1000, statute := "0207.14.00 17.6 cents/kg" },
      { hs := "1006.30.10", adValoremBp := 1120, statute := "1006.30.10 11.2 %" },
      { hs := "1006.30.90", perKgNum := 14, perKgDen := 1000, statute := "1006.30.90 1.4 cents/kg" },
      { hs := "2202.10", perUnitNum := 2, perUnitDen := 1000, statute := "2202.10.00 0.2 cents/liter" },
      { hs := "2203.00", statute := "2203.00.00 Free" },
      { hs := "2204.21.50", perUnitNum := 63, perUnitDen := 1000, statute := "2204.21.50 6.3 cents/liter" },
      { hs := "2204.21.80", perUnitNum := 169, perUnitDen := 1000, statute := "2204.21.80 16.9 cents/liter" },
      { hs := "2208.30", statute := "2208.30.30/.60 Free" },
      { hs := "2402.20.80", adValoremBp := 230, perKgNum := 105, perKgDen := 100, statute := "2402.20.80 $1.05/kg + 2.3 %" },
      { hs := "2402.20.90", adValoremBp := 320, perKgNum := 150, perKgDen := 100, statute := "2402.20.90 $1.50/kg + 3.2 %" },
      { hs := "2710.12.15", perUnitNum := 525, perUnitDen := 158987, statute := "2710.12.15 52.5 cents/bbl (158.987 l)" },
      { hs := "2710.19.11", perUnitNum := 105, perUnitDen := 158987, statute := "2710.19.11 10.5 cents/bbl (158.987 l)" },
      { hs := "3004.90", statute := "3004.90.10/.92 Free" },
      { hs := "4901.99", statute := "4901.99.00 Free" },
      { hs := "6109.10", adValoremBp := 1650, statute := "6109.10.00 16.5 %" },
      { hs := "8471.30", statute := "8471.30.01 Free" },
      { hs := "8517.13", statute := "8517.13.00 Free" },
      { hs := "8703.23", adValoremBp := 250, statute := "8703.23.01 2.5 %" },
      { hs := "8703.80", adValoremBp := 250, statute := "8703.80.00 2.5 %" }],
    otherBp := -1,
    preferences := [{ name := "USMCA, CAFTA-DR and the bilateral FTAs (special program indicators S, P, AU, BH, CL, CO, IL, KR, MA, OM, PA, PE, SG)", partners := ["CA", "MX", "AU", "BH", "CL", "CO", "IL", "KR", "MA", "OM", "PA", "PE", "SG", "CR", "DO", "GT", "HN", "NI", "SV"], statute := "HTSUS column 1 Special: Free" },
      { name := "US-Jordan FTA (JO)", partners := ["JO"], hsExcept := ["2204.21", "2402.20"], statute := "HTSUS column 1 Special: Free (JO)" }],
    mfnIfOriginUnknown := true,
    statute := "Harmonized Tariff Schedule of the United States (19 U.S.C. 1202), 2025 Basic Edition to Revision 32, column 1 General and Special" }

def customsF : Family := customsFamily [tariff] "5123 customs import duties (HTSUS)"

/-- Imported lines whose duty this model cannot settle (incomplete lines; the MFN or preferential duty is still shown). -/
def customsFlags (g : CanonGlobal) : List String :=
  (consumptionC g).zipIdx.flatMap fun ((s, x, c), i) =>
    let hs := (hsNormalize c.hsRaw).getD ""
    if !(x.imported || c.origin != "") || tariff.isDomestic c || !tariff.takesGood s.good then [] else
    let o := if c.origin == "" then "not given" else c.origin
    let pre := s!"5120 customs duty: line {i + 1} ({s.good.name}), origin {o}, hs {hs}: "
    (if true then [pre ++ "2025 additional duties under HTSUS Chapter 99 (IEEPA: EO 14195 China from 4 Feb 2025, EO 14193/14194 Canada and Mexico from 4 Mar 2025, EO 14257 reciprocal tariffs from 5 Apr 2025; s. 232 automobiles from 3 Apr 2025) depend on the entry date, the origin and the good, and are not computed (incomplete)"] else []) ++
    (if ["AG", "AW", "BS", "BB", "BZ", "VG", "CW", "DM", "GD", "GY", "HT", "JM", "MS", "KN", "LC", "VC", "TT"].contains c.origin then [pre ++ "a CBERA beneficiary (special indicator E/R) may enter some goods Free; not modelled, MFN booked (incomplete)"] else [])

def customsUnknown (g : CanonGlobal) : List String := tariff.unknown g ++ customsFlags g

/-- A one-household line with the given consumption lines (for the guards). -/
def custLine (lines : String) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"consumption\":[" ++ lines ++ "]}") with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

def families : List Family := [vatF, exciseF, customsF]

def absent : List Absent :=
  [{ oecd := .vat, why := "no federal value added or general sales tax: 26 U.S.C. Subtitle D (miscellaneous excise taxes) levies only specific excises; general sales taxes are state and local (5112)" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := (when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "California fuel excise requires an identified California terminal-rack removal, refinery-rack removal or non-bulk state entry; other taxable events and exceptions need further facts (R&TC §§ 7362-7364, 60051-60052); the sales tax on fuel is taken at the general rate" ++ when (g.consumption.any fun s => s.good == .tobaccoOther) "federal and California tax on other tobacco products not modelled" ++ when (g.consumption.any (·.good == .beer)) "federal beer: $18 per barrel taken; the first 6 million barrels of each brewer pay $16 (5051 (a) (1) (A) (i))" ++ when (!g.consumption.isEmpty) "sales tax categories (food, medicines, utilities, services exempt or outside) from the structure of the tax, not from R&TC 6353-6369 read; hotels' transient occupancy tax (city) not modelled" ++ when (g.entity == .company) "a company's sales and use tax on its retail sales is modelled as the basket rule on its supplies") ++ customsUnknown g ++ alaskaCigaretteScope g ++ alaskaAlcoholScope g ++ when (californiaFuelDateUnavailable g) "California fuel date: a valid transaction date at the entity level, matching any item date, is needed to select the state fuel rate (incomplete)"

#guard vat.embedded { good := .clothing, amount := 10975 } == 975
#guard vat.embedded { good := .food, amount := 10975 } == 0
-- 100 gallons of gasoline: federal 18.40 dollars, California 59.60
#guard (federal.head!).duty { good := .petrol, amount := 500, quantity := 378541 } == 18
#guard (caFuel2024_25.head!).duty { good := .petrol, amount := 500, quantity := 378541 } == 59
#guard (caFuel2025_26.head!).duty { good := .petrol, amount := 500, quantity := 378541 } == 61
#guard (caFuel2024_25[1]!).duty { good := .diesel, amount := 500, quantity := 378541 } == 45
#guard (caFuel2025_26[1]!).duty { good := .diesel, amount := 500, quantity := 378541 } == 46
-- 1,000 cigarettes: federal 50.33, California 143.50
#guard (federal.find? (·.good == .cigarettes)).get!.duty { good := .cigarettes, amount := 900, quantity := 1000000 } == 50
#guard (california.find? (·.good == .cigarettes)).get!.duty { good := .cigarettes, amount := 900, quantity := 1000000 } == 143
-- T-shirts from Viet Nam: 10 975 / 1,0975 = 10 000; / 1,165 = 8 583; 16.5 % = 1 416
#guard (tariff.charges (custLine "{\"good\":\"clothing\",\"amount\":10975,\"hs\":\"6109.10\",\"origin\":\"VN\"}")).map (·.due) == [1416]
-- from Mexico (USMCA, S): Free
#guard (tariff.charges (custLine "{\"good\":\"clothing\",\"amount\":10975,\"hs\":\"6109.10\",\"origin\":\"MX\"}")).map (·.due) == [0]
-- Chapter 99 flag on every foreign line
#guard (customsUnknown (custLine "{\"good\":\"clothing\",\"amount\":10975,\"hs\":\"6109.10\",\"origin\":\"VN\"}")).length == 1

end UsGlobal.Consumption
