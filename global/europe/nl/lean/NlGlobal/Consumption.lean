import NlGlobal.Pit
import TaxKernel.Global2

/-!
# NL 2025: Omzetbelasting (5111); excises not modelled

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

def vatStatute : String := "Wet op de omzetbelasting 1968 art. 9 lid 1 (21 %), lid 2 onderdeel a (9 %, tabel I); art. 11 (vrijstellingen); art. 25a (KOR)"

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
  if !smallActive g || !smallReady g then [vat.businessCharge g.company vatStatute] else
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

/-- Wet op de accijns article35(1)b,(2):specific plus retail component on taxinclusive price; enactedstructure read in official Staatsblad1991/561, confirmed by Directive2011/64/EU7;2025rates362.12EUR/1000+5%retail,minimum390.42 fromdated officialTEDB; currentconsolidatednationalwording remainsunread
https://zoek.officielebekendmakingen.nl/stb-1991-561.pdf
The specific and retail components are combined before final whole-currency reporting. -/
def cigaretteDue2025 (s : Spend) : Int :=
  let ordinary := divR .down (pos s.quantity * 9053 * 10000 + pos s.amount * 500 * 25000 * 1000) (25000 * 1000 * 10000)
  let minimum := divR .down (pos s.quantity * 19521) (50000 * 1000)
  max ordinary minimum

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Excise duty on cigarettes" s.quantity id
    (fun _ => cigaretteDue2025 s) (event := "cigarettes") (bearer := .consumer)
    (statute := "Wet op de accijns article35(1)b,(2):specific plus retail component on taxinclusive price; enactedstructure read in official Staatsblad1991/561, confirmed by Directive2011/64/EU7;2025rates362.12EUR/1000+5%retail,minimum390.42 fromdated officialTEDB; currentconsolidatednationalwording remainsunread; https://zoek.officielebekendmakingen.nl/stb-1991-561.pdf")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Omzetbelasting", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ businessCharges g
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes))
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
