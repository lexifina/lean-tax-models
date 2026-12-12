import CoGlobal.Transfers

/-!
# CO 2026: impuesto sobre vehículos automotores (5200), builder 5, errata reviewer L2 co 24

Ley 488 de 1998 art. 145 num. 1 (par. 1: yearly adjustment), 2026 values: Decreto 1457 de 2025 art. 1: "Hasta
$57.349.000 1,5% b) Más de $57.349.000 y hasta $129.032.000 2,5% c) Más de $129.032.000 3,5%" (2025: $55.679.000 /
$125.274.000, Decreto 1493 de 2024). Rates, gas-dedicated cap, motorcycles (art. 141, 145 num. 2) and the pro rata for a
first entry into circulation (art. 145 par. 2) as read for 2025. Vehicles first registered up to 2025 pay the whole year;
one first entering circulation in month k + 1 of 2026 pays (12 - k) / 12 of it.
-/

namespace CoGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global AmerCommon CoGlobal CoGlobal.Transfers

def vehSt26 : String := "Ley 488 de 1998 art. 145 (2026 values: Decreto 1457 de 2025 art. 1; errata reviewer L2 co 24, A)"

def vehRule26 (nm : String) (kinds : List String) (fuels : List VehicleFuel) (w : List (VehicleAttr × Int × Int)) (rateBp : Int)
    (st : String) : VehicleTax :=
  { vehRule nm kinds fuels w rateBp st with regTo := 2025 }

def vehBase26 : List (VehicleTax × Int) :=
  [(vehRule26 "Impuesto sobre vehículos automotores (private, to $57.349.000)" vehPriv vehComb [(.value, -1, 57349000)] 150 (vehSt26 ++ " 1 a): 1,5 %"), 150),
   (vehRule26 "Impuesto sobre vehículos automotores (private, to $129.032.000)" vehPriv vehComb [(.value, 57349000, 129032000)] 250 (vehSt26 ++ " 1 b): 2,5 %"), 250),
   (vehRule26 "Impuesto sobre vehículos automotores (private, above $129.032.000)" vehPriv vehComb [(.value, 129032000, -1)] 350 (vehSt26 ++ " 1 c): 3,5 %"), 350),
   (vehRule26 "Impuesto sobre vehículos automotores (gas-dedicated, at most 1 %)" vehPriv [.lpg, .cng] [] 100 (vehSt26 ++ " and par. 6 (Ley 2128 de 2021 art. 17): at most 1 % (every bracket's rate is higher)"), 100),
   (vehRule26 "Impuesto sobre vehículos automotores (motorcycle over 125 cc)" ["motorcycle"] vehComb [(.engineCcm, 125, -1)] 150 (vehSt26 ++ " 2: motorcycles over 125 cc, 1,5 %"), 150),
   (vehRule26 "Impuesto sobre vehículos automotores (motorcycle up to 125 cc: not taxed)" ["motorcycle"] vehComb [(.engineCcm, -1, 125)] 0 "Ley 488 de 1998 art. 141 a): motorcycles up to 125 cc not taxed", 0)]

/-- art. 145 par. 2 and art. 144: a vehicle first entering circulation in month k + 1 of 2026 pays (12 - k) / 12 of the year. -/
def vehNew26 (tr : VehicleTax × Int) : List VehicleTax := (List.range 12).map fun (k : Nat) =>
  { tr.1 with
      name := s!"{tr.1.name} (first in circulation in month {k + 1} of 2026)", regTo := 0, occasion := .registration,
      proRata := false, «when» := tr.1.when ++ [(.firstRegMonth, (k : Int), (k : Int) + 1)],
      parts := [(.value, QtyTable.perUnit (tr.2 * (12 - (k : Int))) 120000)],
      statute := tr.1.statute ++ s!"; art. 145 par. 2, art. 143, 144: first entry into circulation, {12 - k}/12 of the year on the invoice total" }

def vehTs26 : List VehicleTax := vehBase26.map (·.1) ++ vehBase26.flatMap vehNew26

def vehF26 : Family := vehicleTaxFamily "impuesto sobre vehículos automotores" vehTs26

-- 57 000 000: first bracket in 2026 (1,5 % = 855 000), second bracket in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((vehBase26.getD 0 (default, 0)).1).amount 2026 { value := 57000000, fuel := .petrol, firstRegYear := 2020 } == 855000
#guard (vehTs26.filter (·.computes 2026 { value := 57000000, fuel := .petrol, firstRegYear := 2020 })).map (·.name) == ["Impuesto sobre vehículos automotores (private, to $57.349.000)"]
#guard (vehTs.filter (·.computes 2025 { value := 57000000, fuel := .petrol, firstRegYear := 2020 })).map (·.name) == ["Impuesto sobre vehículos automotores (private, to $125.274.000)"]
-- a car first registered in 2025 pays the whole of 2026: 100 000 000 x 2,5 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((vehBase26.getD 1 (default, 0)).1).amount 2026 { value := 100000000, fuel := .petrol, firstRegYear := 2025 } == 2500000
-- first in circulation in April 2026, 80 000 000: 2,5 % x 9/12
#guard (vehTs26.filter (·.computes 2026 { value := 80000000, fuel := .petrol, firstRegYear := 2026, firstRegMonth := 4, newReg := true })).map (fun t => t.amount 2026 { value := 80000000, fuel := .petrol, firstRegYear := 2026, firstRegMonth := 4, newReg := true }) == [1500000]

/-- Res. SDH-000194 de 2025 art. 1 (Registro Distrital 8474, 16.12.2025; año gravable 2026): the residential urban
ranges of Acuerdo 780 de 2020 art. 3 adjusted by the IPVN (10,02 %), per-mil tariffs unchanged (reviewer R1 co 22, A;
builder B2). In bp (5,5 per mil = 55 bp). -/
def predialBp26 (v : Int) : Int :=
  if v ≤ 194307000 then 55 else if v ≤ 207062000 then 56 else if v ≤ 238375000 then 57 else if v ≤ 269690000 then 58 else if v ≤ 301005000 then 59 else if v ≤ 332318000 then 60 else if v ≤ 363632000 then 61 else if v ≤ 394946000 then 62 else if v ≤ 447136000 then 63 else if v ≤ 499330000 then 64 else if v ≤ 551518000 then 65 else if v ≤ 603709000 then 66 else if v ≤ 655899000 then 68 else if v ≤ 708090000 then 70 else if v ≤ 760279000 then 72 else if v ≤ 812470000 then 74 else if v ≤ 864660000 then 76 else if v ≤ 937727000 then 78 else if v ≤ 1010794000 then 80 else if v ≤ 1083859000 then 82 else if v ≤ 1156929000 then 84 else if v ≤ 1229992000 then 86 else if v ≤ 1303058000 then 88 else if v ≤ 1376126000 then 90 else if v ≤ 1449192000 then 92 else if v ≤ 1710142000 then 95 else if v ≤ 1971099000 then 101 else if v ≤ 2232051000 then 108 else if v ≤ 2505139000 then 115 else 123

/-- Impuesto predial unificado 2026: the range's rate on the whole avalúo (whole pesos, down), as 2025. -/
def predial26 (v : Int) : Int := divR .down (predialBp26 (pos v) * pos v) BP

def predialF26 : Family :=
  { name := "4100 impuesto predial unificado (Bogotá)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      (g.assets.zipIdx.filter fun (a, _) => a.kind.isRealEstate).map fun (a, i) =>
        charge .propertyRecurrent "Impuesto predial unificado (Bogotá, residencial urbano)" a.statutoryValue (fun _ => pos a.statutoryValue)
          (fun _ => predial26 a.statutoryValue) (event := s!"asset {i + 1}") (level := .local)
          (statute := "Acuerdo Distrital 648 de 2016 art. 1 (tarifas por rangos de avalúo catastral; rangos ajustados cada año por el IPVN) with the residential urban tariffs of Acuerdo 780 de 2020 art. 3; 2026: Resolución SDH-000194 de 2025 art. 1 (Registro Distrital 8474, 16.12.2025): 2026 ranges, 5,5 per mil up to $194.307.000 ... 12,3 per mil above $2.505.139.000, the range's rate on the whole avalúo") }

/-- The 2025 note on the predial's reading (residential urban, strata not an input) holds for 2026. -/
def predialNotes26 (args : List String) (g : CanonGlobal) : List String :=
  (CoGlobal.Transfers.unsupported args g).filter (·.startsWith "Bogotá predial")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard predial26 100000000 == 550000
#guard predial26 194307000 == 1068688
#guard predial26 194307001 == 1088119
#guard predial26 1010794000 == 8086352
#guard predial26 1010794001 == 8288510
#guard predial26 2276985001 == 26185327
#guard predial26 2505139000 == 28809098
#guard predial26 2505139001 == 30813209
#guard predial26 3000000000 == 36900000
-- the same cases on the 2025 definition (ranges before the IPVN adjustment)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard CoGlobal.Transfers.predial 100000000 == 550000
#guard CoGlobal.Transfers.predial 194307000 == 1107549
#guard CoGlobal.Transfers.predial 194307001 == 1107549
#guard CoGlobal.Transfers.predial 1010794000 == 8490669
#guard CoGlobal.Transfers.predial 1010794001 == 8490669
#guard CoGlobal.Transfers.predial 2276985001 == 28006915
#guard CoGlobal.Transfers.predial 2505139000 == 30813209
#guard CoGlobal.Transfers.predial 2505139001 == 30813209
#guard CoGlobal.Transfers.predial 3000000000 == 36900000
#guard predialBp26 0 == 55

end CoGlobal.Y2026.Transfers
