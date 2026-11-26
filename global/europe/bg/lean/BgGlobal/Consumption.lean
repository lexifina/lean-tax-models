import BgGlobal.Pit
import TaxKernel.Global2

/-!
# BG 2025: Данък върху добавената стойност (5111); excises not modelled

Source: Закон за данък върху добавената стойност, lex.bg (private publisher of the consolidated text with the amendment notes of each provision).
* чл. 66 (изм. ДВ бр. 52 от 2022 г., в сила от 01.07.2022 г.) "(1) Стандартната ставка на данъка е 20 на сто"
* чл. 66а (в сила от 01.01.2023 г.) "Ставката на данъка е 9 на сто за: 1. доставка на услуга по настаняване, предоставяно в хотели ...; 2. доставка на книги ...; 3. доставки на храни, подходящи за бебета"


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel)
Source: European Commission, Taxes in Europe Database (TEDB), BG excise records for the situation on 1 July 2025 (tobacco 4053, alcohol 4051, energy 4052; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21).
* TEDB BG beer (1.7.2025): 1.5 BGN per hl and degree Plato
* TEDB BG still wine (1.7.2025): 0 BGN per hl of product
* TEDB BG ethyl alcohol (1.7.2025): 1100 BGN per hl of pure alcohol
* TEDB BG energy products (1.7.2025): unleaded petrol 710 BGN per 1 000 l
* TEDB BG energy products (1.7.2025): gas oil used as propellant 646 BGN per 1 000 l
* TEDB BG energy products (1.7.2025): gas oil used as heating fuel (non-business use) 646 BGN per 1 000 l
-/

namespace BgGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Данък върху добавената стойност", standard := 2000, reduced := 900, threshold := 0,
    classOf := fun gd => match gd with
      | .hotels | .books => .reduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

def vatStatute : String := "ЗДДС чл. 66 ал. 1 (20 %), чл. 66а (9 %); чл. 38-50 (освободени доставки); чл. 96 (регистрация)"

def excise : Excise :=
  { rates := [
      { good := .wine, name := "Excise duty on still wine", statute := "TEDB BG still wine (1.7.2025): 0 BGN per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 11, onPureAlcohol := true, statute := "TEDB BG ethyl alcohol (1.7.2025): 1100 BGN per hl of pure alcohol" },
      { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 71, perUnitDen := 100, statute := "TEDB BG energy products (1.7.2025): unleaded petrol 710 BGN per 1 000 l" },
      { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 323, perUnitDen := 500, statute := "TEDB BG energy products (1.7.2025): gas oil used as propellant 646 BGN per 1 000 l" },
      { good := .heatingOil, name := "Excise duty on gas oil used as heating fuel (non-business use)", perUnitNum := 323, perUnitDen := 500, statute := "TEDB BG energy products (1.7.2025): gas oil used as heating fuel (non-business use) 646 BGN per 1 000 l" }] }

/-- TEDB BG beer (1.7.2025): 1.5 BGN per hl and degree Plato (kernel 2.1 `ExciseRule`, line field "platoBp"). -/
def gxBeerRule : ExciseRule :=
  { good := .beer, name := "Excise duty on beer", perPlatoNum := 3, perPlatoDen := 200,   statute := "TEDB BG beer (1.7.2025): 1.5 BGN per hl and degree Plato" }

/-! 2025 fix (research entry 3): excise on cigarettes, ЗАДС чл. 39 (Customs consolidation
through ДВ 54/2025; the ДВ 100/2022 and ДВ 26/2025 texts in its transitional part), dated by the purchase:
* 1.1-30.4.2025 (ДВ 100/2022, ал. 1 т. 1 в), т. 2 в), ал. 2 т. 3): 134,5 BGN per 1 000 + 20,5 % of the retail price, at
  least 202,5 BGN per 1 000;
* from 1.5.2025 (ДВ 26/2025, ал. 1 т. 1 а), т. 2 а), ал. 2 т. 1): 131 BGN per 1 000 + 22 %, at least 210 BGN per 1 000.
An undated purchase is split by days between the two (kernel ExciseRule windows). -/
def cig25 : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 1345, perUnitDen := 10000, adValoremBp := 2050, minNum := 2025, minDen := 10000, validTo := "2025-05-01", statute := "ЗАДС чл. 39 (ДВ 100/2022) ал. 1 т. 1 в), т. 2 в), ал. 2 т. 3: 134,5 BGN per 1 000 + 20,5 % of the retail price, at least 202,5 BGN per 1 000, 1.1-30.4.2025" },
   { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 131, perUnitDen := 1000, adValoremBp := 2200, minNum := 21, minDen := 100, validFrom := "2025-05-01", statute := "ЗАДС чл. 39 (ДВ 26/2025) ал. 1 т. 1 а), т. 2 а), ал. 2 т. 1: 131 BGN per 1 000 + 22 % of the retail price, at least 210 BGN per 1 000, from 1.5.2025" }]

/-- ZADSart39: specificplusproportionalexcise, subjectto minimum.
Currentandtransitional2025rates read from CustomsconsolidationDV54/2025.
Fractions remain through component addition and minimum comparison.
https://customs.bg/wps/wcm/connect/customs.bg28892/e0225cb0-6caf-4dda-ba61-030cf90298b3/%D0%97%D0%90%D0%94%D0%A1%D0%BA%D0%BB%D0%B0%D0%B4_2005.2025054+%281%29.pdf?MOD=AJPERES -/
def cigaretteDue2025 (r : ExciseRule) (s : Spend) : Int :=
  let ordinary := divR .down
    (pos s.quantity * r.perUnitNum * BP + pos s.amount * r.adValoremBp * r.perUnitDen * 1000)
    (r.perUnitDen * 1000 * BP)
  max ordinary (divR .down (pos s.quantity * r.minNum) (r.minDen * 1000))

def cigaretteCharges2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then exciseRuleCharges cig25 g else
  (consumptionX g).flatMap fun (s,x) =>
    (cig25.filter (fun r => r.appliesTo g.year s x)).map fun r =>
      let sx := r.scaled g.year s x
      charge .excise r.name sx.1.quantity id (fun _ => cigaretteDue2025 r sx.1)
        (event := "cigarettes") (bearer := .consumer)
        (statute := r.statute ++ "; ZADSart39: exactcomponent sum before wholeBGN output; https://customs.bg/wps/wcm/connect/customs.bg28892/e0225cb0-6caf-4dda-ba61-030cf90298b3/%D0%97%D0%90%D0%94%D0%A1%D0%BA%D0%BB%D0%B0%D0%B4_2005.2025054+%281%29.pdf?MOD=AJPERES")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Данък върху добавената стойност", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ excise.charges g.consumption
       ++ exciseRuleCharges [gxBeerRule] g
       ++ cigaretteCharges2025 g }]

def absent : List Absent :=
  []

def notes : List String := ["BG 5111: lex.bg current text; arts. 66, 66a unchanged since 2022/2023 per their notes", "BG 5121: Excise duties (alcohol, tobacco, motor and heating fuel) (TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company then ["registration threshold (чл. 96) read only in its 2026 wording (EUR): not applied for 2025"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .beer || s.good == .wine || s.good == .spirits) then ["excise (Закон за акцизите и данъчните складове) not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Excise duty on beer: charged by the line's \"platoBp\" (degree Plato x 100); a beer line without it bears no beer duty"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["5121 BG: excise on cigarettes by the purchase date (ЗАДС чл. 39: to 30.4.2025, from 1.5.2025); an undated purchase is split by days"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 BG: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap)"] else [])

#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .hotels, amount := 10900 } == 900
#guard gxBeerRule.dutyOn { good := .beer, amount := 300, quantity := 100000 } { platoBp := 1200 } == 18
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 0
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 440
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 710
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 646
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 646

-- 2025 fix guards: 1 000 cigarettes at 300 BGN: to 30.4 134 + 61 = 195 < 202 (minimum, rounded down) -> 202;
-- from 1.5: 131 + 66 = 197 < 210 -> 210; at 600 BGN: 134 + 123 = 257 and 131 + 132 = 263
#guard (cig25.map fun e => e.dutyOn { good := .cigarettes, amount := 300, quantity := 1000000 } {}) == [202, 210]
#guard (cig25.map fun e => e.dutyOn { good := .cigarettes, amount := 600, quantity := 1000000 } {}) == [257, 263]

end BgGlobal.Consumption
