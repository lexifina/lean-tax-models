import UaGlobal.Other

/-! Ukraine 2026: 5200 транспортний податок (builder 5, errata reviewer L5 ua 8, A). ПКУ п. 267.2.1: a car of at most five
years whose average market value exceeds 375 minimum wages set by law on 1 January of the year; Закон № 4695-IX "Про
Державний бюджет України на 2026 рік" ст. 8: 8 647 UAH from 1 January 2026, so the threshold is 375 x 8 647 =
3 242 625 UAH (2025: 3 000 000). п. 267.4: 25 000 UAH a year, unchanged (ПКУ редакція від 17.09.2026). -/
namespace UaGlobal.Y2026.Other
open TaxKernel TaxKernel.Global UaGlobal.Other

def thr26 : Int := 375 * 8647

def p11uaVeh26 : List VehicleTax :=
  match p11uaVeh with
  | [old, _, _] =>
    [old,
     { name := "Транспортний податок", kinds := ["car"], «when» := [(.value, -1, thr26)], level := .local,
       statute := "ПКУ п. 267.2.1: only cars whose average market value exceeds 375 minimum wages (375 x 8 647 = 3 242 625 UAH on 1 January 2026, Закон № 4695-IX ст. 8) are taxable" },
     { name := "Транспортний податок", kinds := ["car"], «when» := [(.age, -1, 5), (.value, thr26, VehicleTax.noBound)], fixed := 25000, level := .local,
       statute := "ПКУ п. 267.2.1, 267.4: 25 000 UAH a year for each car of at most five years with an average market value above 375 minimum wages (3 242 625 UAH in 2026)" }]
  | l => l

def families : List Family :=
  [{ name := "5200 Транспортний податок (pass 11)", covers := [.useOfGoods],
     run := fun _ g _ => vehicleTaxCharges p11uaVeh26 g (firstOnly := true) }]

/-- the amount of the first tax of `ts` that computes vehicle `v` in 2026 (-1: none computes it) -/
def amt26 (ts : List VehicleTax) (v : Vehicle) : Int :=
  match ts.find? (·.computes 2026 v) with
  | some t => t.amount 2026 v
  | none => -1

-- guards: 3 242 625 untaxed and 3 242 626 taxed in 2026; 3 100 000 untaxed in 2026, taxed in 2025; age limit as before
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11uaVeh26.length == 3
#guard amt26 p11uaVeh26 { kind := "car", fuel := .petrol, value := 3242625, firstRegYear := 2023 } == 0
#guard amt26 p11uaVeh26 { kind := "car", fuel := .petrol, value := 3242626, firstRegYear := 2023 } == 25000
#guard amt26 p11uaVeh26 { kind := "car", fuel := .petrol, value := 3100000, firstRegYear := 2023 } == 0
#guard p11amt p11uaVeh { kind := "car", fuel := .petrol, value := 3100000, firstRegYear := 2023 } == 25000
#guard amt26 p11uaVeh26 { kind := "car", fuel := .petrol, value := 3500000, firstRegYear := 2021 } == 25000
#guard amt26 p11uaVeh26 { kind := "car", fuel := .petrol, value := 3500000, firstRegYear := 2020 } == 0

def notes26 (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Транспортний податок" p11uaVeh26 g).isEmpty then ["5200 Транспортний податок: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Транспортний податок" p11uaVeh26 g).isEmpty then ["5200 Транспортний податок: a vehicle no rule reaches: vehicles other than passenger cars (not objects of the tax) (grade C)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 транспортний податок: the vehicle's value stands for the ministry's average market value and its first-registration year for the year of manufacture"] else [])

end UaGlobal.Y2026.Other
