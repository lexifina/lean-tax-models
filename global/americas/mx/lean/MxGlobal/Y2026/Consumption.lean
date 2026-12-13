import MxGlobal.Consumption

/-!
# MX 2026: IEPS (5121) on tobacco and flavoured drinks (builder 2, y2026 S3)

Source: research `y2026/research/mx.json` entry 4 (grade B): Decreto que reforma la LIEPS (DOF, in force 2026-01-01)
and the Acuerdo DOF 22.12.2025 (official; the consolidated LIEPS on diputados.gob.mx was unreachable):
* art. 2o I C): cigarettes "cuota por cigarro" $0.8516 (2025: $0.6445); cigarros y tabacos labrados 200 % (2025: 160 %;
  the research takes the rate from the reform, the consolidated text not read: B);
* art. 2o I G): flavoured drinks with added sugars $3.0818 per litre (2025: $1.6451); with non-caloric sweeteners (new)
  $1.5000 per litre. The basket's `nonAlcoholic` good is read as sugared (as in 2025; flagged).
Alcoholic drinks (ad valorem 26.5/30/53 %, not checked for 2026) and fuels (2026 cuotas not transcribed) are not in
the 2026 family: listed grade C in `unsupported`.
-/

namespace MxGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global AmerCommon MxGlobal MxGlobal.Consumption

def lines26 : List ExLine :=
  [{ good := .cigarettes, name := "IEPS (cigarros)", num := 8516, den := 10000, advBp := 20000, vatBp := 1600, statute := "LIEPS art. 2o I C) 1 as reformed for 2026 (200 % + $0.8516 per cigarette, Acuerdo DOF 22.12.2025)" },
   { good := .tobaccoOther, name := "IEPS (puros y otros tabacos)", advBp := 20000, vatBp := 1600, statute := "LIEPS art. 2o I C) 2 as reformed for 2026 (200 %)" },
   { good := .nonAlcoholic, name := "IEPS (bebidas saborizadas)", num := 30818, den := 10000, statute := "LIEPS art. 2o I G) as updated for 2026 ($3.0818 per litre, added sugars; Acuerdo DOF 22.12.2025)" },
   -- f29 correction (2026-11-26): the 2026 key carried the 2025 fuel quotas (719 per 100 l of petrol). Acuerdo por el
   -- que se actualizan las cuotas ... para 2026 (SHCP, signed 16.12.2025, DOF 22.12.2025, in force 1.1.2026;
   -- https://dof.gob.mx/nota_detalle_popup.php?codigo=5776844, fetched 2026-11-26): Artículo Segundo "Gasolina menor a
   -- 91 octanos 6.7001 pesos por litro", "Diésel 7.3634 pesos por litro"; Artículo Tercero "Gasolinas y gasavión 17.7591
   -- centavos por litro", "Diésel 21.5491 centavos por litro"; Artículo Cuarto (art. 2o.-A) "Gasolina menor a 91 octanos
   -- 59.1390 centavos por litro", "Diésel 49.0817 centavos por litro". Sums: 7.469081 and 8.069708 pesos per litre (A11 11 Dec: the petrol sum was written 7.468081; 6.7001 + 0.177591 + 0.591390 = 7.469081, LIEPS art. 2o I D) 1 a., H) 3 and art. 2o-A I, Global law mexico-law@7acf88ed, state in force 2026-01-01)
   -- (2025: 7.196402 and 7.775118; every quota x 1.0379). Petrol is read as under 91 octane, as in 2025.
   { good := .petrol, name := "IEPS (gasolina + combustibles fósiles)", num := 7469081, den := 1000000, statute := "LIEPS art. 2o I D) 1 a. (6.7001 per litre) + H) 3 (17.7591 centavos per litre) + art. 2o-A I (59.1390 centavos per litre): 2026 quotas, Acuerdo DOF 22.12.2025" },
   { good := .diesel, name := "IEPS (diésel + combustibles fósiles)", num := 8069708, den := 1000000, statute := "LIEPS art. 2o I D) 1 c. (7.3634 per litre) + H) 5 (21.5491 centavos per litre) + art. 2o-A III (49.0817 centavos per litre): 2026 quotas, Acuerdo DOF 22.12.2025" }]

def families : List Family :=
  [{ name := "5121 excises", covers := [.excise],
     run := fun _ g _ => exciseCharges lines26 g.consumption }]

/-- 2026 (builder 5, research I2/I3 c2025/mx.json entry 11): ISAN with the RMF 2026 Anexo 15 tariff (DOF 28.12.2025):
up to 383 940.35: 2 %; 7 678.67 + 5 %; 11 518.25 + 10 % from 460 728.36; 19 197.04 + 15 % from 537 516.65; 42 233.35 +
17 % from 691 092.35; less 7 % above 1 060 189.93; art. 8 II exempt to 356 934.05, 50 % to 452 116.48. -/
def isanVeh26 : List VehicleTax :=
  [{ name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 356934, 383940)], fixed := 0, parts := [(.listPrice, { steps := [(0, 2)], den := 100 })], multiplierBp := 5000,
     statute := "LFISAN art. 3 I tarifa (RMF 2026 Anexo 15 A, DOF 28.12.2025): cuota fija + rate on the excess, less 7 % of the price above 1 060 189.93; art. 8 II exempt to 356 934.05; 50 % exemption, LFISAN art. 8 II second paragraph" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 383940, 452116)], fixed := 7679, parts := [(.listPrice, { steps := [(383940, 5)], den := 100 })], multiplierBp := 5000,
     statute := "LFISAN art. 3 I tarifa (RMF 2026 Anexo 15 A, DOF 28.12.2025): cuota fija + rate on the excess, less 7 % of the price above 1 060 189.93; art. 8 II exempt to 356 934.05; 50 % exemption, LFISAN art. 8 II second paragraph" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 452116, 460728)], fixed := 7679, parts := [(.listPrice, { steps := [(383940, 5)], den := 100 })],
     statute := "LFISAN art. 3 I tarifa (RMF 2026 Anexo 15 A, DOF 28.12.2025): cuota fija + rate on the excess, less 7 % of the price above 1 060 189.93; art. 8 II exempt to 356 934.05" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 460728, 537516)], fixed := 11518, parts := [(.listPrice, { steps := [(460728, 10)], den := 100 })],
     statute := "LFISAN art. 3 I tarifa (RMF 2026 Anexo 15 A, DOF 28.12.2025): cuota fija + rate on the excess, less 7 % of the price above 1 060 189.93; art. 8 II exempt to 356 934.05" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 537516, 691092)], fixed := 19197, parts := [(.listPrice, { steps := [(537516, 15)], den := 100 })],
     statute := "LFISAN art. 3 I tarifa (RMF 2026 Anexo 15 A, DOF 28.12.2025): cuota fija + rate on the excess, less 7 % of the price above 1 060 189.93; art. 8 II exempt to 356 934.05" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 691092, VehicleTax.noBound)], fixed := 42233, parts := [(.listPrice, { steps := [(691092, 17), (1060189, 10)], den := 100 })],
     statute := "LFISAN art. 3 I tarifa (RMF 2026 Anexo 15 A, DOF 28.12.2025): cuota fija + rate on the excess, less 7 % of the price above 1 060 189.93; art. 8 II exempt to 356 934.05" }]

def isanF26 : Family :=
  { name := "5120 ISAN", covers := [.goodsOther],
    run := fun _ g _ => vehicleTaxCharges isanVeh26 g (firstOnly := true) }

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  isanNotes isanVeh26 2026 g ++
  when (g.consumption.any fun s => s.good == .beer || s.good == .wine || s.good == .spirits) "5121 IEPS (alcoholic drinks, cerveza): carried forward, 2026 unverified (grade C: rates not checked for 2026)"
  ++ when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "5121 IEPS fuels: 2026 quotas of the Acuerdo DOF 22.12.2025; petrol read as under 91 octane (91 and over: 5.6579 per litre + 72.1605 centavos); the weekly estímulo fiscal decrees that lower the art. 2o I D) quota are not applied"
  ++ when (g.consumption.any fun s => s.good == .nonAlcoholic) "IEPS flavoured drinks: read as drinks with added sugars ($3.0818 per litre); drinks with only non-caloric sweeteners pay $1.5000 (LIEPS art. 2o I G) 2026)"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther) "IEPS ad valorem base read from the consumer price net of IEPS and IVA; 2026 tobacco rate 200 % taken from the reform (consolidated LIEPS not read: grade B)"

-- 20 cigarettes: $0.8516 each = 17.03 (2025: $0.6445 each = 12.89)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lines26.find? (·.good == .cigarettes)).get!.specific { good := .cigarettes, amount := 100, quantity := 20000 } == 17
#guard (lines.find? (·.good == .cigarettes)).get!.specific { good := .cigarettes, amount := 100, quantity := 20000 } == 12
-- 20 cigarettes at $100: 200 % ad valorem plus the quota (2026) vs 160 % plus the quota (2025)
#guard (lines26.find? (·.good == .cigarettes)).get!.duty { good := .cigarettes, amount := 100, quantity := 20000 } == 63
#guard (lines.find? (·.good == .cigarettes)).get!.duty { good := .cigarettes, amount := 100, quantity := 20000 } == 56
-- 100 litres: petrol 746.81 (2025: 719.64), diesel 806.97 (2025: 777.51)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lines26.find? (·.good == .petrol)).get!.duty { good := .petrol, amount := 2400, quantity := 100000 } == 746
#guard (lines.find? (·.good == .petrol)).get!.duty { good := .petrol, amount := 2400, quantity := 100000 } == 719
#guard (lines26.find? (·.good == .diesel)).get!.duty { good := .diesel, amount := 2400, quantity := 100000 } == 806
-- 10 litres of flavoured drinks: 30.818 (2025: 16.451)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lines26.find? (·.good == .nonAlcoholic)).get!.duty { good := .nonAlcoholic, amount := 200, quantity := 10000 } == 30
#guard (lines.find? (·.good == .nonAlcoholic)).get!.duty { good := .nonAlcoholic, amount := 200, quantity := 10000 } == 16

-- builder 5: ISAN 2026 and the year boundary. 350 000: exempt in 2026, 3 500 in 2025; 400 000: (7 679 + 5 % x 16 060)
-- / 2 = 4 241 (2026) vs (7 415 + 1 462) / 2 = 4 438 (2025; parts rounded down); 600 000: 19 197 + 15 % x 62 484 = 28 569.6, 28 569 (2025:
-- 30 681); 1 200 000: 42 233 + 17 % x 369 097 + 10 % x 139 811 = 118 960 (statute 128 747.65 - 9 786.70 = 118 960.95) (2025: 118 997)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isanOn isanVeh26 2026 { kind := "car", listPrice := 350000, fuel := .petrol, firstRegYear := 2026, newReg := true } == 0
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 350000, fuel := .petrol, firstRegYear := 2025, newReg := true } == 3500
#guard isanOn isanVeh26 2026 { kind := "car", listPrice := 400000, fuel := .petrol, firstRegYear := 2026, newReg := true } == 4241
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 400000, fuel := .petrol, firstRegYear := 2025, newReg := true } == 4438
#guard isanOn isanVeh26 2026 { kind := "car", listPrice := 600000, fuel := .petrol, firstRegYear := 2026, newReg := true } == 28569
#guard isanOn isanVeh26 2026 { kind := "car", listPrice := 1200000, fuel := .petrol, firstRegYear := 2026, newReg := true } == 118960
#guard isanOn isanVeh26 2026 { kind := "car", listPrice := 600000, fuel := .petrol, firstRegYear := 2025, newReg := true } == 0

end MxGlobal.Y2026.Consumption

-- B8 statute tests: begin
/- B8 (wrong-number detection): LIEPS 2026 quotas on a million units, so that every digit of each quota counts (the
existing guards on 20 cigarettes or 100 litres round the last digits away): art. 2o I D) 1 a. petrol 6.7001 + H) 3 0.177591
+ art. 2o-A I 0.591390 = 7.469081 a litre -> 7,469,081; diesel 7.3634 + 0.215491 + 0.490817 = 8.069708 -> 8,069,708;
art. 2o I G) flavoured drinks with added sugars $3.0818 a litre -> 3,081,800; cigarettes $0.8516 each (transitorio of
7.11.2025) -> 851,600 (law/lieps-art002_gl_20260101.txt, lieps-art002-a_gl_20260101.txt, lieps-trans20251107_gl_20260101.txt). -/
-- provenance: statute (LIEPS arts. 2o I C), D), G), H), 2o-A I, III and transitorio (DOF 7.11.2025), in force 1.1.2026, law/lieps-art002_gl_20260101.txt)
#guard ((MxGlobal.Y2026.Consumption.lines26.find? (·.good == .petrol)).map (·.duty { good := .petrol, amount := 1, quantity := 1000000000 })) == some 7469081
#guard ((MxGlobal.Y2026.Consumption.lines26.find? (·.good == .diesel)).map (·.duty { good := .diesel, amount := 1, quantity := 1000000000 })) == some 8069708
#guard ((MxGlobal.Y2026.Consumption.lines26.find? (·.good == .nonAlcoholic)).map (·.duty { good := .nonAlcoholic, amount := 1, quantity := 1000000000 })) == some 3081800
#guard ((MxGlobal.Y2026.Consumption.lines26.find? (·.good == .cigarettes)).map (·.specific { good := .cigarettes, amount := 1, quantity := 1000000000 })) == some 851600
-- B8 statute tests: end
