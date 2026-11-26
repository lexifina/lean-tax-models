import RuGlobal.Other

/-! # Russia 2026: транспортный налог, Moscow (entry 7)

Закон г. Москвы от 09.07.2008 N 33 ст. 2 (law of 13.11.2024 N 21, enacted 13.11.2024; mos.ru ред. 01.11.2025): for
2026 cars 14 / 31 / 35 / 50 / 75 / 75 / 150 руб. per л.с. (to 100 / 125 / 150 / 200 / 225 / 250 / above), motorcycles
9 / 19 / 50 (to 20 / 35 / above); same reading of kW as in 2025. -/

namespace RuGlobal.Y2026.Other
open TaxKernel TaxKernel.Global RuGlobal.Other

def tn26 : List VehicleTax :=
  [tnRule "car" (-1) 73 14 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили до 100 л.с. (73,55 кВт): в 2026 году 14 руб./л.с.",
   tnRule "car" 73 91 31 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 100 до 125 л.с.: в 2026 году 31 руб./л.с.",
   tnRule "car" 91 110 35 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 125 до 150 л.с.: в 2026 году 35 руб./л.с.",
   tnRule "car" 110 147 50 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 150 до 200 л.с.: в 2026 году 50 руб./л.с.",
   tnRule "car" 147 165 75 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 200 до 225 л.с.: в 2026 году 75 руб./л.с.",
   tnRule "car" 165 183 75 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 225 до 250 л.с.: в 2026 году 75 руб./л.с.",
   tnRule "car" 183 (-1) 150 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 250 л.с.: в 2026 году 150 руб./л.с.",
   tnRule "motorcycle" (-1) 14 9 "Закон г. Москвы N 33 ст. 2, мотоциклы и мотороллеры до 20 л.с. (14,7 кВт): в 2026 году 9 руб./л.с.",
   tnRule "motorcycle" 14 25 19 "Закон г. Москвы N 33 ст. 2, мотоциклы и мотороллеры свыше 20 до 35 л.с.: в 2026 году 19 руб./л.с.",
   tnRule "motorcycle" 25 (-1) 50 "Закон г. Москвы N 33 ст. 2, мотоциклы и мотороллеры свыше 35 л.с.: в 2026 году 50 руб./л.с."]

def tnF26 : Family :=
  { name := "5200 Транспортный налог (Москва)", covers := [.useOfGoods],
    run := fun _ g _ => vehicleTaxCharges tn26 g (firstOnly := true) }

def unsupported (g : CanonGlobal) : List String := tnNotes tn26 g

def tnDue (vs : List VehicleTax) (y : Nat) (v : Vehicle) : List Int := (vs.filter (·.computes y v)).map (·.amount y v)

-- changed bands: 73 kW: 14 x 99,25 = 1 389 (2025: 1 290); 74 kW: 31 x 100,61 = 3 118 (2 817); 150 kW (203,94 hp):
-- 75 x = 15 295 (72 x = 14 683); unchanged: 111 kW 7 545 both years; motorcycle 15 kW: 19 x 20,39 = 387 (346)
#guard tnDue tn26 2026 { kind := "car", engineKw := 73, fuel := .petrol, firstRegYear := 2020 } == [1389]
#guard tnDue tn26 2026 { kind := "car", engineKw := 74, fuel := .petrol, firstRegYear := 2020 } == [3118]
#guard tnDue tn26 2026 { kind := "car", engineKw := 150, fuel := .petrol, firstRegYear := 2020 } == [15295]
#guard tnDue tn25 2025 { kind := "car", engineKw := 150, fuel := .petrol, firstRegYear := 2020 } == [14683]
#guard tnDue tn26 2026 { kind := "car", engineKw := 111, fuel := .petrol, firstRegYear := 2020 } == tnDue tn25 2025 { kind := "car", engineKw := 111, fuel := .petrol, firstRegYear := 2020 }
#guard tnDue tn26 2026 { kind := "motorcycle", engineKw := 15, fuel := .petrol, firstRegYear := 2020 } == [387]

end RuGlobal.Y2026.Other
