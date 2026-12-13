import BgGlobal.Consumption
import TaxKernel.WellFormed

/-!
# BG 2026: ДДС (5111), акцизи (5121), in EUR (builder 2, y2026 S3)

Bulgaria adopted the euro on 1. 1. 2026 (reviewer decision of 2026-11-22: the 2026 key is modelled in **EUR**, the
2025 key stays in BGN). Fixed rate 1 EUR = 1,95583 BGN. Where an act still states BGN, the amount is converted by
**ЗВЕРБ (Закон за въвеждане на еврото в Република България) чл. 13, ал. 1**: "след превалутиране съгласно чл. 12
получената сума се закръглява до втория знак след десетичната запетая на базата на третия знак след десетичната
запетая": "когато третият знак ... е по-малък от пет, вторият знак ... остава непроменен", "равен на или по-голям от
пет, вторият знак ... се увеличава с една единица" (text as reproduced by the Svoge district court,
`europe/bg/law/2026/lev-euro.pdf`, sha256 in `law/2026/SHA256SUMS`). `bgnToEur` below; for positive amounts it is
half-up rounding to the cent.

* **ДДС** (research `y2026/research/bg.json` entry 1, B): TEDB VAT 2026: 20 % / 9 % unchanged: the 2025 VAT reused.
* **Excise** (research entry 2, B; TEDB BG records 4051-4053 situation 1. 7. 2026, `y2026/research/src/tedb/BG`):
  amounts stated in EUR: ethyl alcohol 562,42 EUR per hl of pure alcohol, beer 0,77 EUR per hl and degree Plato,
  unleaded petrol 363,02 and gas oil 330,29 EUR per 1 000 l (each the 2025 BGN amount converted by чл. 13: guards);
  still wine 0. Cigarettes (ЗАДС чл. 39; builder B2, reviewer R2 bg 3): 141 BGN (72,09 EUR) per 1 000 + 21,5 %, at least 222 BGN
  (113,51 EUR) from 1. 1. 2026, then 77 EUR + 21 %, at least 120 EUR from 1. 8. 2026 (`cig26`, by the purchase date).
-/

namespace BgGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global BgGlobal.Consumption

/-- ЗВЕРБ чл. 12-13: BGN (stotinki) to EUR (cents) at 1,95583, rounded on the third decimal (half up). -/
def bgnToEur (st : Int) : Int := divR .halfUp (st * 100000) 195583

def excise26 : Excise :=
  { rates := [
      { good := .wine, name := "Excise duty on still wine", statute := "ЗАДС чл. 31, ал. 1, т. 2 (unamended in ЗДБРБ 2026 § 31, ДВ 69/2026): 'за вино - 0 лв. за 1 хектолитър' (0 EUR)" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 56242, perUnitDen := 10000, onPureAlcohol := true, statute := "ЗАДС чл. 31, ал. 1, т. 5 (unamended in ЗДБРБ 2026 § 31): 1 100 BGN = 562,42 EUR per hl of pure alcohol (ЗВЕРБ чл. 12-13)" },
      { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 36302, perUnitDen := 100000, statute := "ЗАДС чл. 32, ал. 1, т. 2 (unamended in ЗДБРБ 2026 § 31): 710 BGN = 363,02 EUR per 1 000 l (ЗВЕРБ чл. 12-13)" },
      { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 33029, perUnitDen := 100000, statute := "ЗАДС чл. 32, ал. 1, т. 3 (unamended in ЗДБРБ 2026 § 31): 646 BGN = 330,29 EUR per 1 000 l (ЗВЕРБ чл. 12-13)" },
      { good := .heatingOil, name := "Excise duty on gas oil used as heating fuel (non-business use)", perUnitNum := 33029, perUnitDen := 100000, statute := "ЗАДС чл. 33, ал. 1, т. 1 (unamended in ЗДБРБ 2026 § 31): 646 BGN = 330,29 EUR per 1 000 l (ЗВЕРБ чл. 12-13)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

/-- Cigarettes, ЗАДС чл. 39 by the purchase date (reviewer R2 bg 3, A; builder B2): ДВ 26/2025: 141 BGN per 1 000 + 21,5 %,
at least 222 BGN, from 1. 1. 2026 (72,09 / 113,51 EUR by ЗВЕРБ чл. 13); ДВ 69/2026: 77 EUR per 1 000 + 21 %, at least 120 EUR,
from 1. 8. 2026. -/
def cig26 : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 7209, perUnitDen := 100000, adValoremBp := 2150, minNum := 11351, minDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 8 1), statute := "ЗАДС чл. 39 (ДВ 26/2025) ал. 1 т. 1 б), т. 2 б), ал. 2 т. 2: 141 BGN (72,09 EUR) per 1 000 + 21,5 % of the retail price, at least 222 BGN (113,51 EUR) per 1 000, 1. 1.-31. 7. 2026 (ЗВЕРБ чл. 13)" },
   { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 77, perUnitDen := 1000, adValoremBp := 2100, minNum := 120, minDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 8 1), statute := "ЗАДС чл. 39 (ДВ 69/2026) ал. 1 т. 1 а), т. 2 а), ал. 2 т. 1: 77 EUR per 1 000 + 21 % of the retail price, at least 120 EUR per 1 000, from 1. 8. 2026" }]

/-- Beer: 0,77 EUR per hl and degree Plato (1,5 BGN, ЗВЕРБ чл. 13; TEDB BG 4051, 1. 7. 2026). -/
def beer26 : ExciseRule :=
  { good := .beer, name := "Excise duty on beer", perPlatoNum := 77, perPlatoDen := 10000,
    statute := "ЗАДС чл. 31, ал. 1, т. 1 (unamended in ЗДБРБ 2026 § 31): 1,50 BGN = 0,77 EUR per hl and degree Plato (ЗВЕРБ чл. 12-13)" }

def vatStatute26 : String := vatStatute ++ "; 2026: 20 % / 9 % unchanged (TEDB VAT 1. 7. 2026, B); amounts in EUR"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Данък върху добавената стойност", covers := [.vat, .excise],
     run := fun args g prev =>
       vatCharges g vatStatute26
       ++ excise26.charges g.consumption
       ++ exciseRuleCharges (beer26 :: cig26) g }]

/-- Every 2026 line: the currency note. -/
def currencyNote : String :=
  "BG 2026: amounts in EUR (euro from 1. 1. 2026; 1 EUR = 1,95583 BGN; BGN amounts of the acts converted by ЗВЕРБ чл. 13); 2025 lines stay in BGN"

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  [currencyNote]
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["5121 BG 2026: excise on cigarettes by the purchase date (ЗАДС чл. 39: to 31.7.2026, from 1.8.2026); an undated purchase is split by days"] else [])
  ++ (if g.entity == .company then ["registration threshold (чл. 96) not applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Excise duty on beer: charged by the line's \"platoBp\" (degree Plato x 100); a beer line without it bears no beer duty"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 BG: excise on electricity, natural gas and tobacco other than cigarettes not modelled"] else [])

-- ЗВЕРБ чл. 13 on the 2025 BGN amounts gives TEDB's 2026 EUR amounts
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bgnToEur 71000 == 36302 && bgnToEur 64600 == 33029 && bgnToEur 110000 == 56242 && bgnToEur 150 == 77
#guard bgnToEur 13100 == 6698 && bgnToEur 83000 == 42437 && bgnToEur 100 == 51 && bgnToEur 20000 == 10226
#guard excise26.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 363
-- 40 l of alcohol x 5,6242 = 224,97: the kernel's Excise.duty (2.0) rounds down to the unit
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 224
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 440
-- cigarettes (to 31.7.2026 / from 1.8.2026): 1 000 at 150 EUR: 72,09 + 32,25 < 113,51 -> 113 / 77 + 31,50 < 120 -> 120;
-- at 300 EUR: 72,09 + 64,50 = 136,59 -> 136 / 77 + 63 = 140 (the 2025 rules at 300 BGN: 202 / 210, BgGlobal.Consumption)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cig26.map fun e => e.dutyOn { good := .cigarettes, amount := 150, quantity := 1000000 } {}) == [113, 120]
#guard (cig26.map fun e => e.dutyOn { good := .cigarettes, amount := 300, quantity := 1000000 } {}) == [136, 140]
#guard (BgGlobal.Consumption.cig25.map fun e => e.dutyOn { good := .cigarettes, amount := 300, quantity := 1000000 } {}) == [202, 210]
#guard beer26.dutyOn { good := .beer, amount := 300, quantity := 100000 } { platoBp := 1200 } == 9

end BgGlobal.Y2026.Consumption
