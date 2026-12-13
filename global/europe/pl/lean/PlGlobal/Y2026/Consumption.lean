import PlGlobal.Consumption
import TaxKernel.WellFormed

/-!
# Poland 2026: podatek od towarów i usług (5111), akcyza and the fuel charges (5121)

Sources (official texts as in force in 2026, `y2026/pl_s1/law/`, api.sejm.gov.pl ELI):
* **VAT**, tekst jednolity Dz.U. 2026 poz. 1263 (obwieszczenie of 1.9.2026): art. 41 ust. 1, 2, 2a with **art. 146ef
  ust. 1** (period from 1.1.2024 to the end of the year the defence-spending condition names): "stawka podatku, o której
  mowa w art. 41 ust. 1 i 13 … wynosi 23 %", "art. 41 ust. 2 … wynosi 8 %"; załączniki 3 and 10 (8 % / 5 %), unchanged.
  **art. 113 ust. 1**: ustawa z 24.6.2025 (Dz.U. 2025 poz. 896) art. 1: "wyrazy „kwoty 200 000 zł” zastępuje się wyrazami
  „kwoty 240 000 zł”", in force 1.1.2026 (art. 3).
* **Akcyza**, t.j. Dz.U. 2026 poz. 412: **art. 165a ust. 1 lit. e** ("W latach 2022–2026 …"): alkohol etylowy "2026 r. –
  8391,00 zł od 1 hektolitra alkoholu etylowego 100 % vol.", piwo "2026 r. – 11,47 zł od 1 hektolitra za każdy stopień
  Plato", wino "2026 r. – 233,00 zł od 1 hektolitra"; **ust. 2 pkt 1 lit. e** papierosy "2026 r. – 414,00 zł za każde 1000
  sztuk i 32,05 % maksymalnej ceny detalicznej"; art. 89 ust. 1 pkt 2, 6, 9 unchanged ("1529 zł/1000 litrów", "1160
  zł/1000 litrów", "232,00 zł/1000 litrów"). The 2025-26 amending acts (Dz.U. 2025 poz. 1813, 1881; 2026 poz. 414, 1398)
  do not touch these rates (1398: e-cigarette liquid and devices).
* **Opłata paliwowa** 2026: Obwieszczenie Ministra Infrastruktury z 4.12.2025, **M.P. 2025 poz. 1238**: "210,29 zł za
  1000 l benzyn silnikowych", "453,52 zł za 1000 l olejów napędowych".
* **Opłata emisyjna**: Prawo ochrony środowiska, t.j. Dz.U. 2026 poz. 1453, art. 321f: "80 zł za 1000 litrów" (both).
-/

namespace PlGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat := { PlGlobal.Consumption.vat with threshold := 240000 }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "ustawa o VAT art. 41 ust. 1, 2, 2a, art. 146ef ust. 1 (23 %, 8 %, 5 %); art. 43; art. 113 ust. 1 (240 000 zł, Dz.U. 2025 poz. 896, from 1.1.2026); t.j. Dz.U. 2026 poz. 1263"

def akc : String := "ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412"
def petrol : ExciseRule := { PlGlobal.Consumption.petrol with statute := s!"{akc} art. 89 ust. 1 pkt 2 (1529 zł/1000 l)" }
def diesel : ExciseRule := { PlGlobal.Consumption.diesel with statute := s!"{akc} art. 89 ust. 1 pkt 6 (1160 zł/1000 l)" }
def spirits : ExciseRule := { PlGlobal.Consumption.spirits with perUnitNum := 8391, statute := s!"{akc} art. 93 ust. 4, art. 165a ust. 1 pkt 1 lit. e (8391,00 zł / hl 100 % vol., 2026)" }
def beer : ExciseRule := { PlGlobal.Consumption.beer with perPlatoNum := 1147, statute := s!"{akc} art. 94 ust. 4, art. 165a ust. 1 pkt 2 lit. e (11,47 zł / hl and degree Plato, 2026)" }
def wine : ExciseRule := { PlGlobal.Consumption.wine with perUnitNum := 233, statute := s!"{akc} art. 95 ust. 4, art. 165a ust. 1 pkt 3 lit. e (233,00 zł / hl, 2026)" }
def cigarettes : ExciseRule := { PlGlobal.Consumption.cigFrom with perUnitNum := 414, validFrom := none, statute := s!"{akc} art. 99 ust. 2 pkt 1, art. 165a ust. 2 pkt 1 lit. e (414,00 zł / 1000 + 32,05 % MCD, 2026)" }
def rules : List ExciseRule := [petrol, diesel, spirits, beer, wine, cigarettes]

def heatingOil : ExciseRule := { PlGlobal.Consumption.heatingOil with statute := s!"{akc} art. 89 ust. 1 pkt 9 (232,00 zł/1000 l)" }
def oplPalPetrol : ExciseRule := { PlGlobal.Consumption.oplPalPetrol with perUnitNum := 21029, statute := "ustawa o autostradach płatnych oraz o KFD art. 37h, 37j; M.P. 2025 poz. 1238 (210,29 zł/1000 l, 2026)" }
def oplPalDiesel : ExciseRule := { PlGlobal.Consumption.oplPalDiesel with perUnitNum := 45352, statute := "ustawa o autostradach płatnych oraz o KFD art. 37h, 37j; M.P. 2025 poz. 1238 (453,52 zł/1000 l, 2026)" }
def oplEmPetrol : ExciseRule := { PlGlobal.Consumption.oplEmPetrol with statute := "Prawo ochrony środowiska art. 321a, 321f pkt 1 (80 zł/1000 l; t.j. Dz.U. 2026 poz. 1453)" }
def oplEmDiesel : ExciseRule := { PlGlobal.Consumption.oplEmDiesel with statute := "Prawo ochrony środowiska art. 321a, 321f pkt 2 (80 zł/1000 l; t.j. Dz.U. 2026 poz. 1453)" }
def fuelCharges : List ExciseRule := [heatingOil, oplPalPetrol, oplPalDiesel, oplEmPetrol, oplEmDiesel]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 VAT, 5121 akcyza", covers := [.vat, .excise],
     run := fun args g prev =>
       -- Ustawa o VAT art. 106e ust. 7, 9, 11 (Dz.U. 2026 poz. 1263): same gross-price method.
       (if g.consumption.isEmpty then [] else [PlGlobal.Consumption.vatBasketCharge vat g.consumption (vatStatute ++ "; Dz.U. 2026 poz. 1263 art. 106e ust. 7, 9, 11 (2026 gross-price invoice)")])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ exciseRuleCharges rules g
       ++ exciseRuleCharges fuelCharges g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food || s.good == .books || s.good == .medicines || s.good == .hotels || s.good == .restaurants || s.good == .transport) then ["reduced-rate classes taken from annexes 3 and 10 by category (not item by item)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["akcyza on beer by the line's \"platoBp\" (degree Plato x 100); a beer line without it bears none"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["cigarettes: the line's amount is taken as the maximum retail price; art. 99 ust. 4 minimum (105 % at the weighted average price) not applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas) then ["akcyza on electricity (art. 89 ust. 4) and gas not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .newspapers) then ["newspapers at 8 % (zał. 3); regional or local periodicals are 5 % (zał. 10), specialist periodicals as listed"] else [])

-- 2026 values (statute) and the year boundary (the 2025 rule of the same heading gives the 2025 value)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 123 } == 23
#guard vat.net { turnover := 240000, sales := [{ good := .other, net := 240000 }] } == 0
#guard vat.net { turnover := 240001, sales := [{ good := .other, net := 240001 }] } > 0
#guard PlGlobal.Consumption.vat.net { turnover := 240000, sales := [{ good := .other, net := 240000 }] } > 0
-- 100 l at 40 %: 40 l x 83,91 = 3356,40 (2025: 3196)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard spirits.dutyOn { good := .spirits, amount := 9000, quantity := 100000, abvBp := 4000 } {} == 3356
#guard PlGlobal.Consumption.spirits.dutyOn { good := .spirits, amount := 9000, quantity := 100000, abvBp := 4000 } {} == 3196
-- 1 hl at 12 °P: 12 x 11,47 = 137,64 (2025: 131,04)
#guard beer.dutyOn { good := .beer, amount := 900, quantity := 100000 } { platoBp := 1200 } == 137
#guard wine.dutyOn { good := .wine, amount := 2000, quantity := 100000 } {} == 233
-- 1 000 cigarettes at 800 zł: 414 + 256,40 = 670,40 (2025 from March: 601)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cigarettes.dutyOn { good := .cigarettes, amount := 800, quantity := 1000000 } {} == 670
#guard petrol.dutyOn { good := .petrol, amount := 6000, quantity := 1000000 } {} == 1529
#guard oplPalPetrol.dutyOn { good := .petrol, amount := 6000, quantity := 1000000 } {} == 210
#guard oplPalDiesel.dutyOn { good := .diesel, amount := 6000, quantity := 1000000 } {} == 453
#guard oplEmDiesel.dutyOn { good := .diesel, amount := 6000, quantity := 1000000 } {} == 80

end PlGlobal.Y2026.Consumption

-- B9 statute tests: begin (akcyza 2026 at large quantities, wrong-number detection)
/- B9: the existing 2026 guards use 100 litres, 1 hl and 1 000 cigarettes, so the grosze of each rate round away (40 l x
83,91 = 3356,40 -> 3356). Ustawa o podatku akcyzowym (law/akcyza_tj2025.txt) art. 165a ust. 1 pkt 1 lit. e "2026 r. – 8391,00
zł od 1 hektolitra alkoholu etylowego 100 % vol.", pkt 2 lit. e "11,47 zł od 1 hektolitra za każdy stopień Plato", pkt 3 lit. e
"233,00 zł od 1 hektolitra", ust. 2 pkt 1 lit. e "2026 r. – 414,00 zł za każde 1000 sztuk i 32,05 % maksymalnej ceny
detalicznej"; art. 89 ust. 1 pkt 2 1529 zł / 1000 l and pkt 6 1160 zł / 1000 l: 1 000 000 l of spirits at 40 % -> 4 000 hl x
8391 = 33 564 000; 10 000 hl of beer at 12 °P -> 1 376 400; 10 000 hl of wine -> 2 330 000; 1 000 000 cigarettes at
987 654 zł -> 414 000 + 316 543,11 -> 730 543; 1 234 567 l of petrol -> 1 887 652,94 -> 1 887 652; of diesel -> 1 432 097,72
-> 1 432 097 (zł, rounded down). -/
-- provenance: statute (ustawa o podatku akcyzowym arts. 89 ust. 1 pkt 2, 6, 165a ust. 1 pkt 1-3 lit. e, ust. 2 pkt 1 lit. e, law/akcyza_tj2025.txt)
#guard PlGlobal.Y2026.Consumption.spirits.dutyOn { good := .spirits, amount := 1, quantity := 1000000000, abvBp := 4000 } {} == 33564000
#guard PlGlobal.Y2026.Consumption.beer.dutyOn { good := .beer, amount := 1, quantity := 1000000000 } { platoBp := 1200 } == 1376400
#guard PlGlobal.Y2026.Consumption.wine.dutyOn { good := .wine, amount := 1, quantity := 1000000000 } {} == 2330000
#guard PlGlobal.Y2026.Consumption.cigarettes.dutyOn { good := .cigarettes, amount := 987654, quantity := 1000000000 } {} == 730543
#guard PlGlobal.Y2026.Consumption.petrol.dutyOn { good := .petrol, amount := 1, quantity := 1234567000 } {} == 1887652
#guard PlGlobal.Y2026.Consumption.diesel.dutyOn { good := .diesel, amount := 1, quantity := 1234567000 } {} == 1432097
-- B9 statute tests: end
