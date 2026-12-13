import RoGlobal.Consumption

/-! # RO 2026: TVA (5111). Codul fiscal art. 291 as in force since 1.8.2025 (Legea 141/2025): 21 %, 11 %; TEDB VAT 2026
(research ro.json entry 1, secondary, B): no further change in 2026. One period all year (the 2025 family splits undated
lines between 2025 periods). -/

namespace RoGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global RoGlobal.Consumption

def roVat26 : DatedVat :=
  { periods := [{ vat := vat2, statute := "Codul fiscal art. 291 (1) 21 %, (2) 11 % (Legea 141/2025, from 1.8.2025); 2026: unchanged per TEDB 2026 (B)" }],
    undatedSupplies := .split }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 TVA (two rate periods)", covers := [.vat], run := fun args g prev => roVat26.basketCharges g ++ businessVatCharges roVat26 g }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat2.embedded { good := .food, amount := 11100 } == 1100
#guard vat2.embedded { good := .clothing, amount := 12100 } == 2100
#guard vat1.embedded { good := .clothing, amount := 11900 } == 1900

/-- 2026 (builder 5, research I2 c2025/ro.json entry 2): Codul fiscal art. 342 (1) (text unchanged in romania-law HEAD,
art-342 latest version 2025-12-15) and the MF table 1 for 2026: beer 5,83 lei/hl/grad Plato, ethyl alcohol 5 848,49
lei/hl pure alcohol, petrol 3 059,80, diesel 2 804,29 lei/1 000 l, still wine 11 lei/hl (errata reviewer L2 ro 2; was 0 here) (A). -/
def acc26 : List ExciseRule :=
  [{ good := .beer, name := "Acciza (bere)", perPlatoNum := 583, perPlatoDen := 10000, minAbvBp := 50, statute := "Codul fiscal art. 342 (1), anexa 1 pct. 1: 5,83 lei/hl/grad Plato (MF tabel 1, 2026)" },
   { good := .wine, name := "Acciza (vinuri liniștite)", perUnitNum := 11, perUnitDen := 100, statute := "Codul fiscal anexa 1 pct. 2.1: vinuri liniștite 11 lei/hl (MF tabel 1, 2026; errata reviewer L2 ro 2)" },
   { good := .spirits, name := "Acciza (alcool etilic)", perUnitNum := 584849, perUnitDen := 10000, onPureAlcohol := true, statute := "Codul fiscal anexa 1 pct. 5: 5848,49 lei/hl alcool pur (MF tabel 1, 2026)" },
   { good := .petrol, name := "Acciza (benzină fără plumb)", perUnitNum := 305980, perUnitDen := 100000, statute := "Codul fiscal anexa 1 pct. 6: 3059,80 lei/1 000 l (MF tabel 1, 2026)" },
   { good := .diesel, name := "Acciza (motorină)", perUnitNum := 280429, perUnitDen := 100000, statute := "Codul fiscal anexa 1 pct. 7: 2804,29 lei/1 000 l (MF tabel 1, 2026)" }]

-- 100 l of still wine: 11 lei in 2026 (10 from 1.8.2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (acc26.filter (fun r => r.good == .wine)).map (·.dutyOn { good := .wine, amount := 0, quantity := 100000, abvBp := 1200 } {}) == [11]

def cigarettes26 : List ExciseRule :=
  [{ good := .cigarettes, name := "Acciza (țigarete)", perUnitNum := 576360, perUnitDen := 1000000,
     adValoremBp := 1000, minNum := 71897, minDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 1),
     statute := "Codul fiscal343(2),(4)d),(5)-(6), anexa1 pct6, consolidated official2026 text read; Legea141/2025 V(2): 576.360 lei/1000 to31March2026, plus10% declared retail price, minimum718.97 lei/1000 in2026; https://legislatie.just.ro/Public/DetaliiDocument/171282" },
   { good := .cigarettes, name := "Acciza (țigarete)", perUnitNum := 584025, perUnitDen := 1000000,
     adValoremBp := 1000, minNum := 71897, minDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
     statute := "Codul fiscal343(2),(4)d),(5)-(6), anexa1 pct6, consolidated official2026 text read; Ordinul377/27March2026 art1 (official consolidated343 note, MO252/31March2026): 584.025 lei/1000 from1April2026, plus10% declared retail price, minimum718.97 lei/1000; https://legislatie.just.ro/Public/DetaliiDocument/171282" }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cigarettes26.map fun r => r.dutyOn { good := .cigarettes, quantity := 1000000, amount := 0 } {}) == [718, 718]
#guard (cigarettes26.map fun r => r.dutyOn { good := .cigarettes, quantity := 1000000, amount := 10000 } {}) == [1576, 1584]

def accF26 : Family :=
  { name := "5121 Accize armonizate (bere, vin, alcool, carburanți)", covers := [.excise],
    run := fun _ g _ => exciseRuleCharges (acc26 ++ cigarettes26) g }

-- 100 l of 12 degree Plato beer 69,96 -> 69 (2025 from 1.8: 63); 1 l spirits at 40 % 23,39 -> 23; 100 l petrol 305, diesel 280
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (acc26.filter (·.appliesTo 2026 { good := .beer, amount := 0, quantity := 100000, abvBp := 500 } { platoBp := 1200 })).map (·.dutyOn { good := .beer, amount := 0, quantity := 100000, abvBp := 500 } { platoBp := 1200 }) == [69]
#guard (acc26.filter (·.appliesTo 2026 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } {})).map (·.dutyOn { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } {}) == [23]
#guard (acc26.filter (·.appliesTo 2026 { good := .petrol, amount := 0, quantity := 100000 } {})).map (·.dutyOn { good := .petrol, amount := 0, quantity := 100000 } {}) == [305]
#guard (acc26.filter (·.appliesTo 2026 { good := .diesel, amount := 0, quantity := 100000 } {})).map (·.dutyOn { good := .diesel, amount := 0, quantity := 100000 } {}) == [280]

end RoGlobal.Y2026.Consumption
