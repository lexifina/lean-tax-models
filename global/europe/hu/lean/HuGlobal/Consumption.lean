import HuGlobal.Pit
import TaxKernel.Global2

/-!
# HU 2025: Általános forgalmi adó (5111) and published excise rates (5121)

Source: 2007. évi CXXVII. törvény az általános forgalmi adóról, net.jogtar.hu (Wolters Kluwer, private publisher of the consolidated text; njt.hu reset the connection).
* 82. § (1): "Az adó mértéke az adó alapjának 27 százaléka"
* (2) "A 3. számú mellékletben felsorolt termékek, szolgáltatások esetében ... 5 százaléka"
* (3) "A 3/A. számú mellékletben ... 18 százaléka"

## FT review (2026-11-21): daily newspapers and commercial accommodation (ftd_ec_tedb_vat_2025 dev failures)
Same text (net.jogtar.hu, with its amendment notes in `afa.html`):
* **82. § (4)**: "A 3/B. számú mellékletben felsorolt termékek esetében az adó mértéke az adó alapjának 0 százaléka."
  **3/B. számú melléklet 1.**: "Napilap (hetenként legalább négyszer megjelenő kiadvány)" (vtsz. 4902-ből); inserted
  by 2023. évi LIX. törvény 68. §, 3. melléklet, in force from 2024-01-01 (the transitional rule: "a 3/B. számú
  mellékletben foglalt táblázat 1. pontját ... 2024. január 1-jére vagy azt követő időpontra esik"). The household's
  `newspapers` is read as daily newspapers; periodicals ("Folyóirat, más újság", 3. melléklet I. 16.) stay 5 %.
  Items 2-3 of 3/B (prescription-only medicines) were inserted by 2026. évi XL. törvény from 2026-09-01: not 2025.
* **82. § (2)** with **3. melléklet II. rész 5.**: "Kereskedelmi szálláshely-szolgáltatás" at 5 % (established by
  2018. évi XLI. törvény 88. §, 10. melléklet); the model had accommodation at 18 % (3/A., whose II. 1. is repealed).


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel)
Source: European Commission, Taxes in Europe Database (TEDB), HU excise records for the situation on 1 July 2025 (tobacco 4088, alcohol 4085; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21).
* TEDB HU manufactured tobacco (1.7.2025): 32300 HUF per 1 000 cigarettes + 24.0 % of the retail selling price, at least 45200 HUF per 1 000
* TEDB HU beer (1.7.2025): 1870 HUF per hl and % vol (= per litre of pure alcohol)
* TEDB HU still wine (1.7.2025): 0 HUF per hl of product
* TEDB HU ethyl alcohol (1.7.2025): 589040 HUF per hl of pure alcohol
-/

namespace HuGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Általános forgalmi adó", standard := 2700, reduced := 1800, superReduced := 500, threshold := 0,
    classOf := fun gd => match gd with
      | .medicines | .books | .restaurants | .hotels => .superReduced
      | .newspapers => .zero
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

def vatStatute : String := "2007. évi CXXVII. törvény 82. § (1) 27 %, (2) 5 % (3. melléklet, II. 5. szálláshely), (3) 18 % (3/A. melléklet), (4) 0 % (3/B. melléklet 1. napilap, from 2024-01-01); 85.-86. § (mentes)"

/-- Valid continuing-business exemption election for2025, with statutory2024/2025
turnover and other legal conditions already established. Decree5/2025(I25)ss1-4,
MagyarKozlony2025/6p144, raises the limit to18million retrospectively from1Jan2025;
where required the effective election was filed by28Feb2025.
https://magyarkozlony.hu/dokumentumok/adb61fb8113cf966d0ce01fa70ec50c73f1023d2/letoltes
Official NAV application: https://nav.gov.hu/ado/afa/gyakran-ismetelt-kerdesek-az-alanyi-adomentesseg-ertekhataranak-emelesevel-kapcsolatban
VATDirective2006/112art289: no input deduction under the small-enterprise exemption.
New businesses, threshold-crossing transactions and special supplies remain unpriced. -/
def smallActive (g : CanonGlobal) : Bool :=
  g.entity == .company && boolField (g.raw.getObjValD "company") "vatSmallEnterprise" false
def smallPrior (g : CanonGlobal) : Int := intField (g.raw.getObjValD "company") "vatPreviousYearTurnover" (-1)
def smallReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && !boolField (g.raw.getObjValD "company") "vatExemptionWaived" false && smallPrior g >= 0 && smallPrior g <= 18000000
  && g.company.turnover >= 0 && g.company.turnover <= 18000000
  && (g.company.sales ++ g.company.inputs).all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
def businessCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !smallActive g then [vat.businessCharge g.company vatStatute] else
  if !smallReady g then
    -- Decree 5/2025 (I.25.) §§ 3 (1) a), 4: prior-year turnover above the
    -- "18 000 000 forint" election limit, or an explicit waiver, leaves ordinary supplies taxable.
    if g.year == 2025 &&
      (smallPrior g > 18000000 || boolField (g.raw.getObjValD "company") "vatExemptionWaived" false) &&
      (g.company.sales ++ g.company.inputs).all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
    then [vat.businessCharge g.company vatStatute] else []
  else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => 0)
    (event := "supplies") (bearer := .consumer)
    (statute := "Decree5/2025(I25)ss1-4: valid2025exemption,2024and2025turnover<=18000000; VATDirective2006/112art289:no input deduction; https://magyarkozlony.hu/dokumentumok/adb61fb8113cf966d0ce01fa70ec50c73f1023d2/letoltes")]

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "Excise duty on petrol", perUnitNum := 1588, perUnitDen := 10, statute := "Jöt. 110. § (1) a) aa), (4)-(5); NAV 2025 I-IV: 158 800 Ft/ezer liter benzin" }, -- Jöt. 110. §; NAV 2025: "158 800 Ft/ezer liter benzin"
      { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 323, perUnitDen := 10, adValoremBp := 2400, minNum := 226, minDen := 5, statute := "TEDB HU manufactured tobacco (1.7.2025): 32300 HUF per 1 000 cigarettes + 24.0 % of the retail selling price, at least 45200 HUF per 1 000" },
      { good := .beer, name := "Excise duty on beer", perUnitNum := 1870, onPureAlcohol := true, statute := "TEDB HU beer (1.7.2025): 1870 HUF per hl and % vol (= per litre of pure alcohol)" },
      { good := .wine, name := "Excise duty on still wine", statute := "TEDB HU still wine (1.7.2025): 0 HUF per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 29452, perUnitDen := 5, onPureAlcohol := true, statute := "TEDB HU ethyl alcohol (1.7.2025): 589040 HUF per hl of pure alcohol" }] }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Általános forgalmi adó", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ businessCharges g
       ++ excise.charges g.consumption }]

def absent : List Absent :=
  []

def notes : List String := ["HU 5111: consolidated text (jogtar), current", "HU 5121: Excise duties (alcohol, tobacco, motor and heating fuel) (TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if smallActive g && !smallReady g then
    ["5111 incomplete: valid2025 domestic small-enterprise status requires separate nonnegative prior/current qualifying turnover<=18000000 and ordinary domestic supplies; crossing dates/new businesses/special supplies unresolved"] else []) ++
  (if g.consumption.any (fun s => s.good == .food) then ["food at 27 %; milk, eggs, pork, poultry and other 3. melléklet foods are 5 %"] else [])
  ++ (if g.entity == .company && !smallActive g then ["alanyi adómentesség (small-business exemption, 188. §) not read: no threshold applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .diesel || s.good == .heatingOil) then ["5121 HU diesel and heating-oil excise not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .newspapers) then ["newspapers read as daily newspapers (0 %, 3/B. 1.); periodicals 5 % (3. melléklet I. 16.) not distinguished"] else [])
  ++ (if g.consumption.any (fun s => s.good == .diesel || s.good == .heatingOil) then ["5121 HU diesel/heating-oil excise not modelled: Jöt. 110. §"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 HU: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap)"] else [])

#guard vat.embedded { good := .clothing, amount := 12700 } == 2700
#guard vat.embedded { good := .medicines, amount := 10500 } == 500
#guard vat.embedded { good := .hotels, amount := 10500 } == 500
#guard vat.embedded { good := .newspapers, amount := 10500 } == 0
#guard vat.embedded { good := .restaurants, amount := 10500 } == 500
#guard vat.embedded { good := .transport, amount := 12700 } == 2700
#guard excise.duty { good := .petrol, amount := 281850, quantity := 1000000 } == 158800 -- NAV 2025 I-IV: "158 800 Ft/ezer liter benzin"
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 45200
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 9350
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 0
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 235616

end HuGlobal.Consumption
