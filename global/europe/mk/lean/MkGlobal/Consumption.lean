import MkGlobal.Pit
import TaxKernel.Global2

/-!
# MK 2025: Данок на додадена вредност (5111), alcohol and cigarette excises (5121)

Source: PwC Worldwide Tax Summaries, North Macedonia, Corporate - Other taxes, accessed 2025-08-10 (archived copy).
* VAT 18 %; preferential 5 % and 10 %
* 5 %: food, public drinking water, medicines and medical equipment, books / newspapers, passenger transport, accommodation; 10 %: restaurant and catering services (alcohol excluded)
* Ordinary electricity: 18 % (VAT Act art. 29; Gazette 21/2003 art. 4; temporary household relief under arts. 30(1)(20) and 30-б ended, Gazette 163/2021, 57/2022 and 199/2023).
* registration: annual turnover > MKD 2 000 000 (PwC page reviewed 18 February 2025)
-/

namespace MkGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Данок на додадена вредност", standard := 1800, reduced := 500, reduced2 := 1000, threshold := 2000000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .food | .water | .medicines | .books | .newspapers | .transport | .hotels => .reduced
      | .restaurants => .reduced2
      | _ => .standard }

def vatStatute : String := "Закон за данокот на додадена вредност (18 %, 5 %, 10 %; registration above MKD 2 000 000)"

def vatCitation (hasElectricity : Bool) : String := vatStatute ++
  if hasElectricity then "; ordinary electricity: чл. 29 and Службен весник 199/2023 чл. 11" else ""

/-! 2025 fix (research entry 2): excise on cigarettes, Закон за акцизите чл. 84-а (3,253 MKD
a piece, minimum 3,453) plus the yearly steps of чл. 124-а (+0,23 a piece each 1 January from 1.1.2024), and 9 % of the
retail price: 3,713 MKD a piece + 9 %, at least 3,913 MKD a piece in 2025. B: unofficial consolidation (Customs), and
the 209/23 enacting text (whether the base amounts are pre- or post-1.1.2024) not read in the original cigarette review. -/
def cig25 : ExciseRule :=
  { good := .cigarettes, name := "Акциза (цигари)", perUnitNum := 3713, perUnitDen := 1000, adValoremBp := 900,
    minNum := 3913, minDen := 1000,
    statute := "Закон за акцизите чл. 84-а и чл. 124-а (2025: 3,713 MKD a piece + 9 % of the retail price, at least 3,913 MKD a piece)" }

/-! Customs-hosted Excise Act, arts. 57-59 (consolidation through 209/2023,
amendment 265/2024 read): standard beer 4 MKD per litre per percent ABV;
wine zero; ethyl alcohol and spirits 340 MKD per litre of pure alcohol.
https://www.customs.gov.mk/content/documents/Акцизи/Закон за акцизите неофицијален пречистен текст.docx
These are 2025 standard releases; producer-specific refunds require further facts. -/
def alcohol25 : List ExciseRule :=
  [{ good := .beer, name := "Акциза (пиво)", perUnitNum := 400, onPureAlcohol := true,
     statute := "Excise Act arts. 57(1)(1),58(1),59(1)(1): 4 MKD/litre/ABV percent; Customs official-hosted consolidation" },
   { good := .wine, name := "Акциза (вино)", perUnitNum := 0,
     statute := "Excise Act arts. 57(1)(2),58(2),59(1)(2): zero MKD/litre for still and sparkling wine" },
   { good := .spirits, name := "Акциза (етил алкохол и жестоки пијалаци)", perUnitNum := 340, onPureAlcohol := true,
     statute := "Excise Act arts. 57(1)(5),58(5),59(1)(5): 340 MKD/litre of pure alcohol at 20C" }]

def cigarClass (sub : String) (year : Nat) : Option (String × Int × String) :=
  match sub with
  | "cigars" => some ("Акциза (пури)", if year == 2026 then 2937 else 2737, "85-а(1), 124-а(2)")
  | "cigarillos" => some ("Акциза (цигарилоси)", if year == 2026 then 1400 else 1300, "85-а(2), 124-а(3)")
  | _ => none

def cigarInput (spend : Spend) (facts : SpendX) (year : Nat) : Option (String × Int × String) :=
  if spend.good == .tobaccoOther && 0 < spend.quantity && 0 < spend.amount then cigarClass facts.sub year else none

def cigarCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (spend, facts) => do
    let (name, specific, articles) ← cigarInput spend facts g.year
    let due := divR .down (spend.quantity * specific + spend.amount * 9000) 100000
    return flatCharge .excise name due (event := "consumption")
      (base := spend.quantity) (statute := s!"Закон за акцизите чл. {articles} ({g.year}), Службен весник 209/2023")

def tobaccoMassClass (spend : Spend) (facts : SpendX) : Option (String × String) :=
  if spend.good != .tobaccoOther || facts.massG <= 0 then none else
    match facts.sub with
    | "fineCutTobacco" => some ("Акциза (фино сецкан тутун)", "80(2), 85-а(3)")
    | "otherSmokingTobacco" => some ("Акциза (друг тутун за пушење)", "80(3), 85-а(4)")
    | "waterpipeTobacco" => some ("Акциза (тутун за водено луле)", "80(1)(3), 85-а(4)")
    | "snuffTobacco" => some ("Акциза (тутун за шмркање)", "80(4), 85-а(5)")
    | "chewingTobacco" => some ("Акциза (тутун за џвакање)", "80(5), 85-а(5)")
    | _ => none

def tobaccoSpecificInput (spend : Spend) (facts : SpendX) (year : Nat) : Option (String × Int × Int × Int × String) :=
  if spend.good != .tobaccoOther then none else
    match facts.sub with
    | "heatedTobacco" =>
      if 0 < facts.massG then
        some ("Акциза (несогорлив тутунски производ)", facts.massG, if year == 2026 then 5050 else 4700, 1000,
          "80(6), 82(8), 85-а(6), 124-а(5)")
      else none
    | "eLiquid" =>
      if 0 < spend.quantity then
        some ("Акциза (течност за електронска цигара)", spend.quantity, if year == 2026 then 36 else 34, 10,
          "80(7), 82(10), 85-а(7), 124-а(6)")
      else none
    | _ => do
      let (name, articles) ← tobaccoMassClass spend facts
      return (name, facts.massG, if year == 2026 then 2750 else 2600, 1000, articles ++ ", 124-а(4)")

def tobaccoSpecificCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (spend, facts) => do
    let (name, units, numerator, denominator, articles) ← tobaccoSpecificInput spend facts g.year
    let due := divR .down (units * numerator) denominator
    return flatCharge .excise name due (event := "consumption")
      (base := units) (statute := s!"Закон за акцизите чл. {articles} ({g.year}), Службен весник 209/2023")

def excF (rules : List ExciseRule) : Family :=
  { name := "5121 Акциза (цигари)", covers := [.excise], run := fun _ g _ =>
      exciseRuleCharges (rules ++ if g.year == 2025 then alcohol25 else []) g ++ cigarCharges g ++ tobaccoSpecificCharges g }
def excNotes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .cigarettes) then ["5121 excise on cigarettes: чл. 84-а + yearly steps of чл. 124-а from an unofficial consolidation (B)"] else [])
  ++ (if (consumptionX g).any (fun (spend, facts) => spend.good == .tobaccoOther &&
      (cigarInput spend facts g.year).isNone && (tobaccoSpecificInput spend facts g.year).isNone) then
      ["5121 other tobacco excise (чл. 85-а): supply an eligible product class and net weight (tobacco mixture for heated tobacco), liquid volume, or pieces and registered retail value for cigars and cigarillos"] else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Данок на додадена вредност", covers := [.vat],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else
          [vat.basketCharge g.consumption (vatCitation (g.consumption.any (·.good == .electricity)))])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then
          [vat.businessCharge g.company (vatCitation ((g.company.sales ++ g.company.inputs).any (·.good == .electricity)))]
          else []) }, excF [cig25]]

def absent : List Absent :=
  []

def notes : List String := ["MK 5111: PwC, last reviewed 18 February 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the EU-style structure the source describes (health, education, finance, insurance, residential rent), not quoted item by item"] else [])
  ++ (if g.consumption.any (·.good != .electricity) then ["the act's own text not reached: rates from PwC Worldwide Tax Summaries (reliable secondary host)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["excise (Закон за акцизите (not read)) not modelled"] else [])
  ++ excNotes g

#guard vat.embedded { good := .clothing, amount := 11800 } == 1800
#guard vat.embedded { good := .food, amount := 10500 } == 500
#guard vat.embedded { good := .restaurants, amount := 11000 } == 1000
#guard vat.net { turnover := 2000000, sales := [{ good := .other, net := 2000000 }] } == 0

-- 2025 fix guards: 200 cigarettes for 1 500 MKD: 200 x 3,713 = 742 (rounded down) + 9 % x 1 500 = 135 -> 877;
-- 200 for 300 MKD: 742 + 27 = 769 < minimum 200 x 3,913 = 782 -> 782
#guard cig25.dutyOn { good := .cigarettes, amount := 1500, quantity := 200000 } {} == 877
#guard cig25.dutyOn { good := .cigarettes, amount := 300, quantity := 200000 } {} == 782

end MkGlobal.Consumption
