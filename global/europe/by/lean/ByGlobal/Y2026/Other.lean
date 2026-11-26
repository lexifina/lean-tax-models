import ByGlobal.Other

/-! Belarus 2026: 5200 транспортный налог (by 9). Налоговый кодекс, Особенная часть, as
served by pravo.by on 2026-11-22, приложение 27 as amended by Закон № 127-З
(30.12.2025) from 1.1.2026: individuals, passenger cars by permitted maximum mass (≤ 1,5 / 1,75 / 2 / 2,25 / 2,5 / 3 / > 3 t)
75 / 99 / 124 / 148 / 177 / 196 / 270 BYN a year (2025: 70 / 92 / 116 / 138 / 161 / 183 / 253); organisations (and
individual entrepreneurs from 2026) ≤ 1 / 2 / 3 / > 3 t 196 / 253 / 309 / 393 (2025: 183 / 237 / 289 / 368).
ст. 307-2 п. 2 still exempts M1 cars driven only by an electric motor "по 31 декабря 2025 года" in that text: in 2026 they
are objects of the tax and pay by mass. ст. 307-1 - 307-9 otherwise unchanged. -/
namespace ByGlobal.Y2026.Other
open TaxKernel TaxKernel.Global ByGlobal.Other

def p11byInd26 : QtyTable := QtyTable.ofCeilings [(1500, 75), (1750, 99), (2000, 124), (2250, 148), (2500, 177), (3000, 196)] 270
def p11byOrg26 : QtyTable := QtyTable.ofCeilings [(1000, 196), (2000, 253), (3000, 309)] 393
/-- the 2025 zero rows less the electric-car exemption, which ended on 31.12.2025 -/
def p11byZero26 : List VehicleTax := p11byZero.filter (fun t => t.fuels.isEmpty)
def p11byVeh26 (company : Bool) : List VehicleTax :=
  p11byZero26 ++ [{ name := "Транспортный налог", kinds := ["car"], parts := [(.massKg, if company then p11byOrg26 else p11byInd26)], statute := if company then "НК ст. 307-5 п. 1, ст. 307-7 п. 1, приложение 27 п. 1.1 (Закон № 127-З of 30.12.2025, from 1.1.2026): organisation or individual entrepreneur, passenger car by permitted maximum mass (BYN a year)"
               else "НК ст. 307-5 п. 1, ст. 307-7 п. 1, приложение 27 п. 2.1 (Закон № 127-З of 30.12.2025, from 1.1.2026): individual, passenger car by permitted maximum mass (BYN a year)" }]

def families : List Family :=
  [{ name := "5200 Транспортный налог (11)", covers := [.useOfGoods],
     run := fun _ g _ => vehicleTaxCharges (p11byVeh26 (g.entity == .company)) g (firstOnly := true) }]

def notes26 (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Транспортный налог" (p11byVeh26 (g.entity == .company)) g).isEmpty then ["5200 Транспортный налог: a vehicle lacks an attribute the rate needs (incomplete)"] else [])
  ++ (if !(vehicleTaxUnmatched "Транспортный налог" (p11byVeh26 (g.entity == .company)) g).isEmpty then ["5200 Транспортный налог: a vehicle no rule reaches: motorcycles, lorries, buses, trailers (приложение 27 other rows, not modelled) (incomplete)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 транспортный налог: massKg is read as the permitted maximum mass; veteran and disability reductions and the high-comfort increase (ст. 307-7 п. 11) not modelled (incomplete for them)"] else [])

def amt26 (ts : List VehicleTax) (v : Vehicle) : Int :=
  match ts.find? (·.computes 2026 v) with
  | some t => t.amount 2026 v
  | none => -1

-- guards: each moved amount on a case (2025 figure through the 2025 rows), the electric car taxed only in 2026, the
-- pre-1992 car exempt in both years
#guard p11byZero26.length + 1 == p11byZero.length
#guard amt26 (p11byVeh26 false) { kind := "car", fuel := .petrol, massKg := 1850, firstRegYear := 2018 } == 124
#guard p11amt (p11byVeh false) { kind := "car", fuel := .petrol, massKg := 1850, firstRegYear := 2018 } == 116
#guard amt26 (p11byVeh26 false) { kind := "car", fuel := .petrol, massKg := 1500, firstRegYear := 2018 } == 75
#guard amt26 (p11byVeh26 false) { kind := "car", fuel := .diesel, massKg := 3100, firstRegYear := 2018 } == 270
#guard amt26 (p11byVeh26 true) { kind := "car", fuel := .diesel, massKg := 1850, firstRegYear := 2018 } == 253
#guard amt26 (p11byVeh26 true) { kind := "car", fuel := .diesel, massKg := 3100, firstRegYear := 2018 } == 393
#guard amt26 (p11byVeh26 false) { kind := "car", fuel := .electric, massKg := 2100, firstRegYear := 2023 } == 148
#guard p11amt (p11byVeh false) { kind := "car", fuel := .electric, massKg := 2100, firstRegYear := 2023 } == 0
#guard amt26 (p11byVeh26 false) { kind := "car", fuel := .petrol, massKg := 1300, firstRegYear := 1990 } == 0

end ByGlobal.Y2026.Other
