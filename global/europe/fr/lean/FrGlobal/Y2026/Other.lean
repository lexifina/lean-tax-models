import FrGlobal.Other

/-! # France 2026: 5200 malus CO2 (CIBS L. 421-62, barème WLTP "pour l'année 2026")

Barème as written by loi n° 2025-127 du 14 février 2025 (LFI 2025) art. 27, read at france-law
codes/code-des-impositions-sur-les-biens-et-services/L421-62.md HEAD (research fr.json entry 9 and RESEARCH_ERRATA
2026-11-22, `research/src/fr/malus_2026_L421-62.txt`, 86 rows, grade A): below 108 g/km 0 €; 108 g/km 50 €; … 191 g/km
79 911 €; above 191 g/km 80 000 €, for vehicles first registered in 2026. L. 421-59, L. 421-67 (electric and hydrogen
exempt) unchanged in the HEAD text. Builder 2. -/

namespace FrGlobal.Y2026.Other
open TaxKernel TaxKernel.Global FrGlobal.Other

def malus26 : QtyTable := QtyTable.ofCeilings [(107, 0), (108, 50), (109, 75), (110, 100), (111, 125), (112, 150), (113, 170), (114, 190), (115, 210), (116, 230), (117, 240), (118, 260), (119, 280), (120, 310), (121, 330), (122, 360), (123, 400), (124, 450), (125, 540), (126, 650), (127, 740), (128, 818), (129, 898), (130, 983), (131, 1074), (132, 1172), (133, 1276), (134, 1386), (135, 1504), (136, 1629), (137, 1761), (138, 1901), (139, 2049), (140, 2205), (141, 2370), (142, 2544), (143, 2726), (144, 2918), (145, 3119), (146, 3331), (147, 3552), (148, 3784), (149, 4026), (150, 4279), (151, 4543), (152, 4818), (153, 5105), (154, 5404), (155, 5715), (156, 6126), (157, 6637), (158, 7248), (159, 7959), (160, 8770), (161, 9681), (162, 10692), (163, 11803), (164, 13014), (165, 14325), (166, 15736), (167, 17247), (168, 18858), (169, 20569), (170, 22380), (171, 24291), (172, 26302), (173, 28413), (174, 30624), (175, 32935), (176, 35346), (177, 37857), (178, 40468), (179, 43179), (180, 45990), (181, 48901), (182, 51912), (183, 55023), (184, 58134), (185, 61245), (186, 64356), (187, 67467), (188, 70578), (189, 73689), (190, 76800), (191, 79911)] 80000

def veh26 : List VehicleTax :=
  p10frVeh ++
  [{ name := "Taxe sur les émissions de CO2 des véhicules de tourisme (malus)", kinds := [.car], occasion := .registration,
     regFrom := 2026, regTo := 2026, parts := [(.co2GKm, malus26)],
     statute := "CIBS L. 421-59 1°, L. 421-62: barème WLTP pour l'année 2026 (LFI 2025 art. 27; france-law HEAD)" }]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Taxe sur les émissions de CO2 des véhicules de tourisme (malus) (pass 10)", covers := [.useOfGoods],
     run := fun args g prev => vehicleTaxCharges veh26 g (firstOnly := true) }]

/-- 2026 (builder 5, research I c2025/fr.json entry 8): L. 421-75 barème "pour les années à compter de 2026" (loi
2025-127 art. 27, enacted 14.2.2025; france-law HEAD): up to 1 499 kg 0, 1 500-1 699 10 €, 1 700-1 799 15, 1 800-1 899
20, 1 900-1 999 25, from 2 000 30 €. From 1.3.2026 (loi 2026-103 art. 58 IV): L. 421-79 exempts electric and hydrogen
cars; L. 421-79-1 abates 100 kg (micro and non-rechargeable hybrids) and 200 kg, within 15 % of the mass, for plug-in
hybrids (range above 50 km, L. 421-78 3°; taken so for fuel pluginHybrid): the 15 % limit never binds where the tax is
due (from 1 700 kg); L. 421-77: 600 kg for 8 seats held by a legal person (not applied). Jan-Feb2026 electric/hydrogen exemption and ordinary non-rechargeable hybrid100kg
allowance are read in dated L421-78 and L421-79-1. Owner VEHICLE_PERIOD_SOURCES.md
records official DILA XML, original operative words, hashes and both-year conditions. -/
def masseBareme26 : QtyTable := { steps := [(1499, 1000), (1699, 1500), (1799, 2000), (1899, 2500), (1999, 3000)], den := 100 }
def masseBareme26h : QtyTable := { steps := [(1599, 1000), (1799, 1500), (1899, 2000), (1999, 2500), (2099, 3000)], den := 100 }
def masseBareme26p : QtyTable := { steps := [(1699, 1000), (1899, 1500), (1999, 2000), (2099, 2500), (2199, 3000)], den := 100 }
def masse26 : List VehicleTax :=
  [{ name := masseName, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026,
     fuels := [.petrol, .diesel, .lpg, .cng, .other], parts := [(.massKg, masseBareme26)],
     statute := "CIBS L. 421-72, L. 421-75: barème pour les années à compter de 2026 (0 to 1 499 kg; 10 / 15 / 20 / 25 / 30 € per kg from 1 500 / 1 700 / 1 800 / 1 900 / 2 000 kg)" },
   { name := masseName, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026,
     fuels := [.electric, .hydrogen], «when» := [(.firstRegMonth, 2, 12)],
     statute := "CIBS L. 421-79 2° (loi 2026-103 art. 58, from 1.3.2026): hydrogen and electric vehicles exempt" },
   { name := masseName, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026,
     fuels := [.hybrid], «when» := [(.firstRegMonth, 2, 12)], parts := [(.massKg, masseBareme26h)],
     statute := "CIBS L. 421-75, L. 421-79-1 (loi 2026-103, from 1.3.2026): hybrids, mass less 100 kg" },
   { name := masseName, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026,
     fuels := [.pluginHybrid], «when» := [(.firstRegMonth, 2, 12)], parts := [(.massKg, masseBareme26p)],
     statute := "CIBS L. 421-75, L. 421-79-1 (loi 2026-103, from 1.3.2026): plug-in hybrids, mass less 200 kg (within 15 % of the mass)" },
   { name := masseName, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026,
     fuels := [.electric, .hydrogen], «when» := [(.firstRegMonth, 0, 2)],
     statute := "CIBS L421-78, version2022-01-01 to2026-03-01 (LEGIARTI000044603109): exclusively electric/hydrogen vehicles exempt in January-February2026" },
   { name := masseName, kinds := [.car], occasion := .registration, regFrom := 2026, regTo := 2026,
     fuels := [.hybrid], «when» := [(.firstRegMonth, 0, 2)], parts := [(.massKg, masseBareme26h)],
     statute := "CIBS L421-79-1, version2023-12-31 to2026-03-01 (LEGIARTI000048806661): 100kg allowance for electricity-containing vehicles outside L421-78/79; ordinary non-rechargeable hybrid January-February2026" }]

/-- CIBS L.421-74: the mass tax is limited to the applicable maximum CO2 tariff
less the CO2 tax for this vehicle. L.421-62 sets the 2026 WLTP maximum at 80000 EUR.
Official text: https://www.legifrance.gouv.fr/codes/texte_lc/LEGITEXT000044595989/ .
Only vehicles reached by both existing 2026 calculations receive this adjustment. -/
def cappedMasseCharges26 (g : CanonGlobal) : List Charge :=
  g.vehicles.zipIdx.flatMap fun (v, k) =>
    let ms := (masse26.filter (fun t => t.computesIn g v)).take 1
    ms.map fun t =>
      let c := t.toChargeIn g v k
      match (veh26.filter (fun ct => ct.computesIn g v)).head? with
      | none => c
      | some ct =>
        let limit := max 0 (80000 - (ct.toChargeIn g v k).due)
        if v.firstRegYear == 2026 && c.due > limit then
          { c with gross := limit, due := limit, statute := c.statute ++ "; CIBS L.421-74: mass tax limited to the maximum CO2 tariff less this vehicle's CO2 tax" }
        else c

def masseF26 : Family :=
  { name := "5200 Taxe sur la masse en ordre de marche (malus au poids)", covers := [.useOfGoods],
    run := fun _ g _ => cappedMasseCharges26 g }

def masseUnsupported26 (g : CanonGlobal) : List String :=
  (masseNotes masse26
    "5200 Taxe sur la masse en ordre de marche: a car no rule reaches: plug-in hybrid cars first registered in January or February2026 (read L421-79 requires homologated electric city range above50km, not represented), cars first registered before 2026 (décote L. 421-73) (grade C)"
    "5200 Taxe sur la masse en ordre de marche: the 600 kg abatement of L. 421-77 (8 seats or more, held by a legal person) is not applied (grade C)"
    (fun v => 80000 - malus26.amount v.co2GKm) g).filter
      (fun note => !(note.startsWith "5200 Taxe sur la masse en ordre de marche: the limit of L. 421-74"))
  ++ (if g.vehicles.any (fun v => v.newReg && v.fuel == .pluginHybrid) then ["5200 Taxe sur la masse en ordre de marche: a plug-in hybrid is taken to have an electric range above 50 km (L. 421-78 3°: 200 kg abatement) (grade B)"] else [])

/-- The 2025 notes for 2026 lines: the "no rule reaches" note only when `veh26` misses a newly registered vehicle; the
taxe fixe notes kept (that family is `.same` for 2026: builder B1, research fr 10). -/
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let missed := g.vehicles.any fun v => v.newReg && !(veh26.any (·.selects g.year v))
  masseUnsupported26 g ++ (FrGlobal.Other.unsupported args g).filter fun t =>
    !(t.startsWith "5200 Taxe sur la masse") && (missed || !(t.startsWith "5200 Taxe sur les émissions de CO2 des véhicules de tourisme (malus): a vehicle no rule reaches"))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard malus26.amount 107 == 0
#guard malus26.amount 108 == 50
#guard malus26.amount 150 == 4279
#guard malus26.amount 191 == 79911
#guard malus26.amount 192 == 80000
-- year boundary: 150 g/km 3 119 € under the 2025 barème, 4 279 € under 2026; 112 g/km 0 € in 2025, 150 € in 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p10frMalus.amount 150 == 3119
#guard p10frMalus.amount 112 == 0 && malus26.amount 112 == 150
#guard (veh26.filter (·.selects 2026 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2026, newReg := true })).length == 1

-- builder 5: taxe sur la masse 2026, with the year boundary (1 550 kg: 0 in 2025, 510 € in 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard masseBareme26.amount 1499 == 0
#guard masseBareme26.amount 1500 == 10
#guard masseBareme26.amount 1600 == 1010
#guard masseBareme26.amount 2000 == 8030
#guard masseBareme25.amount 1550 == 0 && masseBareme26.amount 1550 == 510
#guard masseBareme25.amount 2000 == 5525 && masseBareme26.amount 2000 == 8030
#guard (masse26[3]!).amount 2026 { kind := "car", massKg := 1800, fuel := .pluginHybrid, firstRegYear := 2026, firstRegMonth := 4, newReg := true } == 1010
#guard (masse26[2]!).amount 2026 { kind := "car", massKg := 1600, fuel := .hybrid, firstRegYear := 2026, firstRegMonth := 4, newReg := true } == 10
#guard (masse26[1]!).amount 2026 { kind := "car", massKg := 2500, fuel := .electric, firstRegYear := 2026, firstRegMonth := 4, newReg := true } == 0
#guard (masse26.filter (·.selects 2026 { kind := "car", massKg := 2500, fuel := .electric, firstRegYear := 2026, firstRegMonth := 2, newReg := true })).length == 1

-- O2D statute tests (13 Dec 2026): mass tax 2026 marginal barème, hand-computed from the law
-- provenance: statute (CIBS L. 421-75, france-law blob ccb17e68 / law/legi/cibs_L421-75_LEGIARTI000051214824.txt: « Barème pour les années à compter de 2026 »: « Jusqu'à 1 499 » 0, « De 1 500 et 1 699 » 10, « De 1 700 à 1 799 » 15, « De 1 800 à 1 899 » 20, « De 1 900 à 1 999 » 25, « A partir de 2 000 » 30 €/kg)
-- 2 345 kg: 200*10 + 100*15 + 100*20 + 100*25 + 346*30 = 2000+1500+2000+2500+10380 = 18380; 1 777 kg: 200*10 + 78*15 = 3170
#guard masseBareme26.amount 2345 == 18380 && masseBareme26.amount 1777 == 3170
-- provenance: statute (CIBS L. 421-79-1, france-law blob 9b688a7a, 2026 rows: « Hybride non rechargeable » « Abattement de 100 kg », « Hybride rechargeable » « Abattement de 200 kg* » (within 15 % of the mass), applied to the L. 421-75 2026 barème)
-- hybrid 2 345 kg -> 2 245 kg: 2000+1500+2000+2500 + 246*30 (7380) = 15380; hybrid 1 777 -> 1 677: 178*10 = 1780
#guard masseBareme26h.amount 2345 == 15380 && masseBareme26h.amount 1777 == 1780
-- plug-in 2 345 kg -> 2 145 kg (15 % of 2 345 = 351 > 200): 8000 + 146*30 (4380) = 12380; plug-in 1 777 -> 1 577 (15 % = 266 > 200): 78*10 = 780
#guard masseBareme26p.amount 2345 == 12380 && masseBareme26p.amount 1777 == 780

end FrGlobal.Y2026.Other

-- B1 statute tests: begin (expected tariffs are the printed barème, not the model output)
-- provenance: statute (CIBS art. L. 421-62, « Barème CO2, méthode dite WLTP, pour l'année 2026 »: « Inférieures à 108 » 0 €, then each gram from 108 to 191, « Supérieures à 191 » 80000 €; LEGIARTI000051214838, law/legi/cibs_L421-62_LEGIARTI000051214838.txt, quoted)
#guard ((List.range 86).map fun i => FrGlobal.Y2026.Other.malus26.amount (((107 + i : Nat)) : Int)) == [0, 50, 75, 100, 125, 150, 170, 190, 210, 230, 240, 260, 280, 310, 330, 360, 400, 450, 540, 650, 740, 818, 898, 983, 1074, 1172, 1276, 1386, 1504, 1629, 1761, 1901, 2049, 2205, 2370, 2544, 2726, 2918, 3119, 3331, 3552, 3784, 4026, 4279, 4543, 4818, 5105, 5404, 5715, 6126, 6637, 7248, 7959, 8770, 9681, 10692, 11803, 13014, 14325, 15736, 17247, 18858, 20569, 22380, 24291, 26302, 28413, 30624, 32935, 35346, 37857, 40468, 43179, 45990, 48901, 51912, 55023, 58134, 61245, 64356, 67467, 70578, 73689, 76800, 79911, 80000]
#guard FrGlobal.Y2026.Other.malus26.amount 0 == 0 && FrGlobal.Y2026.Other.malus26.amount 251 == 80000
-- B1 statute tests: end
