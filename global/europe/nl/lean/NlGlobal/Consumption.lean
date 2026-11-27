import NlGlobal.Pit
import TaxKernel.Global2

/-!
# NL 2025/2026: Omzetbelasting (5111); excise duties (5121)

Source: Wet op de omzetbelasting 1968 (BWBR0002629), wetten.overheid.nl (official), version "Geldend van 01-01-2025 t/m 31-12-2025".
* art. 9: "1 De belasting bedraagt 21 percent. 2 In afwijking van het eerste lid bedraagt de belasting: a. 9 percent voor leveringen van goederen en diensten, genoemd in de bij deze wet behorende tabel I"


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel)
Source: European Commission, Taxes in Europe Database (TEDB), NL excise records for the situation on 1 July 2025 (tobacco 4137, alcohol 4135, energy 4136; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21).
* TEDB NL manufactured tobacco (1.7.2025): 362.12 EUR per 1 000 cigarettes + 5.0 % of the retail selling price, at least 390.42 EUR per 1 000
* TEDB NL beer (1.7.2025): 8.12 EUR per hl and % vol (= per litre of pure alcohol)
* TEDB NL still wine (1.7.2025): 95.69 EUR per hl of product
* TEDB NL ethyl alcohol (1.7.2025): 1827 EUR per hl of pure alcohol
* TEDB NL energy products (1.7.2025): unleaded petrol 789.1 EUR per 1 000 l
* TEDB NL energy products (1.7.2025): gas oil used as propellant 516.25 EUR per 1 000 l
* TEDB NL energy products (1.7.2025): gas oil used as heating fuel (non-business use) 516.25 EUR per 1 000 l
-/

namespace NlGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Omzetbelasting", standard := 2100, reduced := 900, threshold := 0,
    classOf := fun gd => match gd with
      | .food | .nonAlcoholic | .water | .medicines | .books | .newspapers | .hotels | .transport | .restaurants => .reduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

/-- Wet OB9(1): "De belasting bedraagt 21 percent";9(2)a:"9 percent ... tabel I".
TableI.b11(2025): "het verstrekken van logies binnen het kader van het hotel-,
pension- en vakantiebestedingsbedrijf ... slechts voor een korte periode".
TableI.b11 is removed in2026; b10 camping and b12 food remain separate categories.
The canonical hotels category denotes hotel-night accommodation (kernel API).
Domestic short stays:11(1)b2 excludes this letting from the property exemption;
6b locates the service where the property is. No camping or meal reclassification.
https://wetten.overheid.nl/BWBR0002629/2025-01-01 (held2025 SHA497484246c721f74e4f11152b822efaae68dce70c8b8cc9f61c4790ec56ae21c)
https://wetten.overheid.nl/BWBR0002629/2026-01-01 (SHA4a087e954cce057af5f3a36b4101d488a3957882ad2639800d640a2808174b7d)
Full wording/conditions: owners/NL/HOTEL_VAT_REVIEW.md. -/
def vatForYear (year : Nat) : Vat :=
  if year == 2026 then
    { vat with classOf := fun gd => if gd == .hotels then .standard else vat.classOf gd }
  else vat

def vatStatute : String := "Wet op de omzetbelasting 1968 art. 9 lid 1 (21 %), lid 2 onderdeel a (9 %, tabel I); art. 11 (vrijstellingen); art. 25a (KOR)"

def vatStatuteFor (g : CanonGlobal) : String :=
  vatStatute ++
  (if g.year == 2026 &&
      (g.consumption.any (fun s => s.good == .hotels) ||
       (g.company.sales ++ g.company.inputs).any (fun s => s.good == .hotels)) then
    "; 2026 hotel accommodation: Wet OB art.9(1),11(1)b2; TableI.b11 removed from2026-01-01, standard21%; TableI.b10 camping and b12 food unchanged; https://wetten.overheid.nl/BWBR0002629/2026-01-01"
  else "")

/-- Wet OB 1968 art. 25a(1),(4),(5),(7),(9), versions 2025-01-01 and 2026-01-01:
"niet meer bedraagt dan € 20.000"; "heeft geen recht op aftrek van belasting".
Held official pages and hashes: Both years retain this limit.
https://wetten.overheid.nl/BWBR0002629/2025-01-01
Caller supplies already established effective status throughout represented ordinary domestic
supplies, including registration/election and exclusion conditions. Prior/current turnover
are statutory aggregates. Crossings, new businesses, special supplies and adjustments unpriced. -/
def smallActive (g : CanonGlobal) : Bool :=
  g.entity == .company && boolField (g.raw.getObjValD "company") "vatSmallEnterprise" false
def smallPrior (g : CanonGlobal) : Int := intField (g.raw.getObjValD "company") "vatPreviousYearTurnover" (-1)
def smallReady (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026)
  && smallPrior g >= 0 && smallPrior g <= 20000
  && g.company.turnover >= 0 && g.company.turnover <= 20000
  && !boolField (g.raw.getObjValD "company") "vatExemptionWaived" false
  && (g.company.sales ++ g.company.inputs).all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
def businessCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  -- Art. 25a(9): an unestablished or ineligible election leaves the ordinary charge in place.
  -- A current-year crossing still needs transaction timing; smallWarnings states that limit.
  if !smallActive g || !smallReady g then [(vatForYear g.year).businessCharge g.company (vatStatuteFor g)] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => 0)
    (event := "supplies") (bearer := .consumer) (statute := s!"Wet OB 1968 art. 25a(1),(4),(5),(7),(9): effective domestic exemption, turnover at most EUR 20000, no input deduction; https://wetten.overheid.nl/BWBR0002629/{g.year}-01-01")]

def excise : Excise :=
  { rates := [
      { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 9053, perUnitDen := 25000, adValoremBp := 500, minNum := 19521, minDen := 50000, statute := "TEDB NL manufactured tobacco (1.7.2025): 362.12 EUR per 1 000 cigarettes + 5.0 % of the retail selling price, at least 390.42 EUR per 1 000" },
      { good := .beer, name := "Excise duty on beer", perUnitNum := 203, perUnitDen := 25, onPureAlcohol := true, statute := "TEDB NL beer (1.7.2025): 8.12 EUR per hl and % vol (= per litre of pure alcohol)" },
      { good := .wine, name := "Excise duty on still wine", perUnitNum := 9569, perUnitDen := 10000, statute := "TEDB NL still wine (1.7.2025): 95.69 EUR per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 1827, perUnitDen := 100, onPureAlcohol := true, statute := "TEDB NL ethyl alcohol (1.7.2025): 1827 EUR per hl of pure alcohol" },
      { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 7891, perUnitDen := 10000, statute := "TEDB NL energy products (1.7.2025): unleaded petrol 789.1 EUR per 1 000 l" },
      { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 413, perUnitDen := 800, statute := "TEDB NL energy products (1.7.2025): gas oil used as propellant 516.25 EUR per 1 000 l" },
      { good := .heatingOil, name := "Excise duty on gas oil used as heating fuel (non-business use)", perUnitNum := 413, perUnitDen := 800, statute := "TEDB NL energy products (1.7.2025): gas oil used as heating fuel (non-business use) 516.25 EUR per 1 000 l" }] }

/-- Wet op de accijns35(1)b, separately read2025-01-01 and2026-01-01:
"een ad-valoremaccijns van 5% van de kleinhandelsprijs alsmede een specifieke
accijns van € 362,12 per 1000 stuks ... in totaal ten minste € 390,42".
Art35(2): "de prijs, met inbegrip van alle belastingen en de kosten van de verpakking".
The canonical quantity represents cigarette equivalents; art35(4) long-roll conversion
and art35(3) comparable price for warehouse consumption require upstream facts.
Combine the specific and retail components before existing whole-EUR reporting.
https://wetten.overheid.nl/BWBR0005251/2025-01-01 SHA6ce82b0a4f1c6d30a26ff88cfbf01beba804536e17b539c664018a9221169d60
https://wetten.overheid.nl/BWBR0005251/2026-01-01 SHA65b6636da6475322eeb568f681264a111937ac20de7e996e4120decd2421c11d
Full conditions and rounding distinction: owners/NL/CIGARETTE_YEAR_REVIEW.md. -/
def cigaretteDue (s : Spend) : Int :=
  let ordinary := divR .down (pos s.quantity * 9053 * 10000 + pos s.amount * 500 * 25000 * 1000) (25000 * 1000 * 10000)
  let minimum := divR .down (pos s.quantity * 19521) (50000 * 1000)
  max ordinary minimum

def cigaretteCharge (year : Nat) (s : Spend) : Charge :=
  charge .excise "Excise duty on cigarettes" s.quantity id
    (fun _ => cigaretteDue s) (event := "cigarettes") (bearer := .consumer)
    (statute := s!"Wet op de accijns35(1)b,(2):5% of tax-inclusive retail price plus EUR362.12/1000, minimumEUR390.42/1000; components combined before whole-EUR reporting; https://wetten.overheid.nl/BWBR0005251/{year}-01-01")

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  lines.map (cigaretteCharge 2025)

/-- Wet op de accijns7(1),2025/2026: "ten minste € 26,13";7(2) repeats
"€ 26,13 per hectoliter". Article7(1): "van een volumeprocent alcohol
naar beneden wordt afgerond op één decimaal". Article6: "meer dan 0,5%vol".
The existing ordinary rate remains; the minimum also applies under7(2).
This proportional consumer calculation does not infer small-brewery eligibility
or declaration aggregation. Sources/conditions: owners/NL/BEER_STRENGTH_REVIEW.md,
the same three dated official copies and hashes as the wine rule below. -/
def beerRateCharges (year : Nat) (ordinary : Excise) (s : Spend) : List Charge :=
  if (year == 2025 || year == 2026) && s.good == .beer && s.abvBp > 50 then
    let rounded : Spend := { s with abvBp := divR .down (pos s.abvBp) 10 * 10 }
    let revised : Excise := { rates := ordinary.rates.map fun r =>
      if r.good == .beer then { r with minNum := 2613, minDen := 10000, statute := r.statute ++ s!"; Wet op de accijns7(1),(2): minimum EUR26.13 per hl; proportional consumer incidence; https://wetten.overheid.nl/BWBR0005251/{year}-01-01" ++ (if rounded.abvBp != s.abvBp then "; Article7(1): strength rounded down to one decimal percent" else "") }
      else r }
    if revised.duty rounded != ordinary.duty s then revised.charges [rounded]
    else ordinary.charges [s]
  else ordinary.charges [s]

/-- Wet op de accijns10,2025/2026: "niet meer dan 8,5% vol € 47,95" per hl;
"meer dan 8,5% vol € 95,69". Art8a/9 require legal wine above1.2%vol.
The supplied wine category establishes classification; strength selects this rate.
Consumer incidence uses the existing proportional quantity/output convention;
Article10 declaration-volume rounding needs declaration aggregation upstream.
https://wetten.overheid.nl/BWBR0005251/2025-01-01 SHA6ce82b0a4f1c6d30a26ff88cfbf01beba804536e17b539c664018a9221169d60
https://wetten.overheid.nl/BWBR0005251/2026-01-01 SHA65b6636da6475322eeb568f681264a111937ac20de7e996e4120decd2421c11d
Official2026-06-20 XML SHA9ccbdd6f6b8c46cf22c5c53012f5eaa5a21f818c41c553217f7566a6ed70b767;
full URL, original words and conditions: owners/NL/WINE_STRENGTH_REVIEW.md. -/
def wineRateCharges (year : Nat) (ordinary : Excise) (xs : List Spend) : List Charge :=
  xs.flatMap fun s =>
    if (year == 2025 || year == 2026) && s.good == .wine && s.abvBp > 120 && s.abvBp <= 850 then
      ({ rates := [{ good := .wine, name := "Excise duty on still wine", perUnitNum := 4795, perUnitDen := 10000, statute := s!"Wet op de accijns8a/9,10(a): legally classified wine above1.2% through8.5%vol inclusive, EUR47.95 per hl; proportional consumer incidence; https://wetten.overheid.nl/BWBR0005251/{year}-01-01" }] } : Excise).charges [s]
    else beerRateCharges year ordinary s

/-- Wet OB 1968 art. 9(1): "De belasting bedraagt 21 percent"; art. 9(2)(a):
"9 percent ... tabel I". Official versions read 2026-11-27:
2025 https://wetten.overheid.nl/BWBR0002629/2025-01-01
SHA256 19abdd251e6321b2258daeab0eebe8b7f53738ee03ce5ca98a0c1bf75db92183;
2026 https://wetten.overheid.nl/BWBR0002629/2026-01-01
SHA256 99e489fc2ffa9512e7e10aa2db9e1cb1c44885fd63c8af282b5c769576a2dd10.
Consumption amounts are tax-inclusive (the canonical basket input contract).
Keep each embedded-VAT fraction exact until the basket is totalled; converting
individual lines to whole euros discards part of the statutory percentage.
Belastingdienst instruction (current page read2026-11-27):
"dan rondt u het 3e cijfer achter de komma af op hele centen",
"U rondt het totaalbedrag af". Choose total rounding consistently.
https://www.belastingdienst.nl/wps/wcm/connect/bldcontentnl/belastingdienst/zakelijk/btw/administratie_bijhouden/facturen_maken/btw-bedrag_afronden
SHA256 53076fd118b6ba1a440b716304209396b8caf4ce5495f06ef6f4a74216528718.
Round the total half-up to cents, then convert once to the whole-unit Charge
representation. Rate classification comes from vatForYear, including 2026 hotels. -/
def vatBasketAmount (v : Vat) (xs : List Spend) : Int :=
  let fraction : Int × Int := xs.foldl (fun (n, d) s =>
    let r := v.rateOf s.good
    let den := BP + r
    (n * den + pos s.amount * r * d, d * den)) (0, 1)
  let cents := divR .halfUp (100 * fraction.1) fraction.2
  cents / 100

def vatBasketCharge (g : CanonGlobal) : Charge :=
  let v := vatForYear g.year
  charge .vat v.name (isum (g.consumption.map (·.amount))) id
    (fun _ => vatBasketAmount v g.consumption) (event := "basket")
    (bearer := .consumer)
    (statute := vatStatuteFor g ++ "; art. 9: statutory embedded-VAT fractions totalled before whole-unit output conversion")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Omzetbelasting", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vatBasketCharge g])
       ++ businessCharges g
       ++ wineRateCharges g.year excise (g.consumption.filter (fun s => s.good != .cigarettes))
       ++ cigaretteCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["NL 5111: wetten.overheid.nl, geldend 2025-01-01 t/m 2025-12-31", "NL 5121: Excise duties (alcohol, tobacco, motor and heating fuel) (TEDB situation on 1.7.2025)"]

/-- The ordinary charge remains visible when the stated exemption cannot be established. -/
def smallWarnings (g : CanonGlobal) : List String :=
  if smallActive g && !smallReady g then
    ["5111: ordinary VAT reported; domestic exemption needs prior and current turnover at most EUR 20000, effective status and ordinary supplies. Partial-year threshold crossings, new businesses, adjustments and missing facts are not computed."] else []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  smallWarnings g ++
  (if g.entity == .company && !smallActive g then ["kleineondernemersregeling (art. 25a, optional exemption up to 20 000 euro) not applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exemptions (art. 11) by category, not quoted"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then ["excise (Wet op de accijns (BWBR0005135; fetched, rates not extracted)) not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 NL: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap)"] else [])

#guard vat.embedded { good := .clothing, amount := 12100 } == 2100
#guard vat.embedded { good := .food, amount := 10900 } == 900
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 612
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 40
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 95
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 730
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 789
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 516
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 516

end NlGlobal.Consumption
