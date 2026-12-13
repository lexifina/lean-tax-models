import RuGlobal.Place
import RuGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import RuGlobal.FamilyIds

/-!
# RU 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes recorded by the registry (Transport tax (НК гл. 28, regional), mineral extraction tax (гл. 26)): tried the registry's row (background, not a read text); not modelled; would unlock: the statutes named in the registry row

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: obsolete placement: transport tax belongs to 5200; mineral extraction tax is sector-only (minor)
-/

namespace RuGlobal.Other
open TaxKernel TaxKernel.Global

/-- 2025 fix (builder 5, research reviewer I c2025/ru.json entry 7): транспортный налог, Moscow (НК РФ гл. 28; Закон г.
Москвы от 09.07.2008 N 33 ст. 2 as worded by the law of 13.11.2024 N 21, which sets dated rates for 2025-2036; mos.ru
consolidated text ред. 01.11.2025, A). Rate per horsepower by band, on all the power (not marginal): cars up to 100 /
125 / 150 / 200 / 225 / 250 / above 250 л.с. 13 / 28 / 35 / 50 / 72 / 75 / 150 руб.; motorcycles up to 20 / 35 / above
35 л.с. 8 / 17 / 50 руб. The input gives kW: hp = kW x 1,35962 (1 л.с. = 0,73549875 кВт), so the bands are read on
whole kW (73 / 91 / 110 / 147 / 165 / 183 kW for cars, 14 / 25 kW for motorcycles: each whole kW falls in the band of
its hp) and the tax is rate x 1,35962 per kW, rounded down (the registered hp may differ by rounding: grade B); months
held / 12 (НК ст. 362 п. 3). Electric cars, the art. 4 benefits and the luxury multiplier of НК ст. 362 п. 2 (average
cost of 10 million and more) are not applied (grade C). -/
def tnName : String := "Транспортный налог (Москва)"
def tnHp : Int := 135962
def tnRule (kind : String) (lo hi rate : Int) (st : String) : VehicleTax :=
  { name := tnName, kinds := [kind], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .hydrogen, .other],
    «when» := [(.engineKw, lo, hi)], parts := [(.engineKw, QtyTable.perUnit (rate * tnHp) 100000)], level := .state,
    statute := st }
def tn25 : List VehicleTax :=
  [tnRule "car" (-1) 73 13 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили до 100 л.с. (73,55 кВт): в 2025 году 13 руб./л.с.",
   tnRule "car" 73 91 28 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 100 до 125 л.с.: в 2025 году 28 руб./л.с.",
   tnRule "car" 91 110 35 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 125 до 150 л.с.: в 2025 году 35 руб./л.с.",
   tnRule "car" 110 147 50 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 150 до 200 л.с.: в 2025 году 50 руб./л.с.",
   tnRule "car" 147 165 72 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 200 до 225 л.с.: в 2025 году 72 руб./л.с.",
   tnRule "car" 165 183 75 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 225 до 250 л.с.: в 2025 году 75 руб./л.с.",
   tnRule "car" 183 (-1) 150 "Закон г. Москвы от 09.07.2008 N 33 ст. 2 (ред. 13.11.2024 N 21), легковые автомобили свыше 250 л.с.: в 2025 году 150 руб./л.с.",
   tnRule "motorcycle" (-1) 14 8 "Закон г. Москвы N 33 ст. 2, мотоциклы и мотороллеры до 20 л.с. (14,7 кВт): в 2025 году 8 руб./л.с.",
   tnRule "motorcycle" 14 25 17 "Закон г. Москвы N 33 ст. 2, мотоциклы и мотороллеры свыше 20 до 35 л.с.: в 2025 году 17 руб./л.с.",
   tnRule "motorcycle" 25 (-1) 50 "Закон г. Москвы N 33 ст. 2, мотоциклы и мотороллеры свыше 35 л.с.: в 2025 году 50 руб./л.с."]

-- Exact 2025 passenger-car passport power path for registered Moscow assets.
/-- Passenger-car passport horsepower, where it is given on a vehicle asset.
Law No. 33 art. 2 as amended by Moscow Law No. 21 of 13.11.2024 art. 2:
https://www.mos.ru/authority/documents/doc/54780220/ . -/
def tnHpRate25 (hp : Int) : Int :=
  if hp ≤ 100 then 13 else if hp ≤ 125 then 28 else if hp ≤ 150 then 35 else
  if hp ≤ 200 then 50 else if hp ≤ 225 then 72 else if hp ≤ 250 then 75 else 150

/-- Asset vehicle records have the same order as the asset prefix of `g.vehicles`.
Company vehicles without an asset record keep the existing kilowatt rule. -/
def tnRawAssetVehicle (g : CanonGlobal) (k : Nat) : Lean.Json :=
  ((g.assets.zipIdx.filter (fun (a, _) => a.kind == .vehicle)).map
    (fun (_, i) => assetJson g i)).getD k Lean.Json.null

def tnExactHp25 (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  let hp := TaxKernel.K.«engineHp».int (tnRawAssetVehicle g k) (-1)
  g.year == 2025 && 0 < hp && v.kind == .car && RuGlobal.RuPlace.ofText v.region == RuGlobal.RuPlace.code77 && v.fuel == .petrol &&
    0 ≤ v.value && v.value < 10000000

def tnCharge25 (g : CanonGlobal) (v : Vehicle) (k : Nat) : List Charge :=
  if tnExactHp25 g v k then
    let hp := TaxKernel.K.«engineHp».int (tnRawAssetVehicle g k) (-1)
    [charge .useOfGoods "транспортный налог (Москва)" hp (fun x => x)
      (fun x => x * tnHpRate25 hp * Int.ofNat v.months / 12)
      (event := s!"vehicle {k + 1} ({v.source})") (level := .state)
      (statute := "Moscow Law No. 33 art. 2, as amended by Law No. 21 of 13.11.2024 art. 2; Tax Code art. 362(3); https://www.mos.ru/authority/documents/doc/54780220/")]
  else
    let ms := tn25.filter (·.computesIn g v)
    (ms.take 1).map (·.toChargeIn g v k)

def tnCharges25 (g : CanonGlobal) : List Charge :=
  g.vehicles.zipIdx.flatMap (fun (v, k) => tnCharge25 g v k)

def tnF : Family :=
  { name := "5200 Транспортный налог (Москва)", id := some RuGlobal.FamilyIds.fam5200, covers := [.useOfGoods],
    run := fun _ g _ => tnCharges25 g }

def tnNotes (vs : List VehicleTax) (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown tnName vs g).isEmpty then ["5200 Транспортный налог: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched tnName vs g).isEmpty then ["5200 Транспортный налог: a vehicle no rule reaches: electric cars, buses, trucks, boats (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => vs.any (·.selects g.year v)) then ["5200 Транспортный налог: horsepower taken as engineKw x 1,35962 (grade B); the benefits of Moscow law N 33 art. 4 not applied"] else [])
  ++ (if g.vehicles.any (fun v => v.kind == .car && 10000000 ≤ v.value) then ["5200 Транспортный налог: the multiplier 3 for cars of an average cost of 10 million roubles and more (НК ст. 362 п. 2, Minpromtorg list) is not applied (grade C)"] else [])

def tnNotes25 (g : CanonGlobal) : List String :=
  if g.vehicles.zipIdx.all (fun (v, k) => tnExactHp25 g v k) then [] else tnNotes tn25 g

def families : List Family := [tnF]

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  tnNotes25 g
  ++ (if true then ["6000 Other taxes recorded by the registry: not modelled (grade C: the registry's row (background, not a read text); not modelled)"] else [])


-- 2025 fix guards (builder 5): 110 kW (149,56 hp) car: 35 x 149,56 = 5 234; 111 kW (150,92 hp): 50 x = 7 545; 73 kW
-- (99,25 hp): 13 x = 1 290; 74 kW: 28 x 100,61 = 2 817; 200 kW (271,92 hp): 150 x = 40 788; 6 months: half
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tn25.filter (·.computes 2025 { kind := "car", engineKw := 110, fuel := .petrol, firstRegYear := 2020 })).map (·.amount 2025 { kind := "car", engineKw := 110, fuel := .petrol, firstRegYear := 2020 }) == [5234]
#guard (tn25.filter (·.computes 2025 { kind := "car", engineKw := 111, fuel := .petrol, firstRegYear := 2020 })).map (·.amount 2025 { kind := "car", engineKw := 111, fuel := .petrol, firstRegYear := 2020 }) == [7545]
#guard (tn25.filter (·.computes 2025 { kind := "car", engineKw := 73, fuel := .petrol, firstRegYear := 2020 })).map (·.amount 2025 { kind := "car", engineKw := 73, fuel := .petrol, firstRegYear := 2020 }) == [1290]
#guard (tn25.filter (·.computes 2025 { kind := "car", engineKw := 74, fuel := .diesel, firstRegYear := 2020 })).map (·.amount 2025 { kind := "car", engineKw := 74, fuel := .diesel, firstRegYear := 2020 }) == [2817]
#guard (tn25.filter (·.computes 2025 { kind := "car", engineKw := 200, fuel := .petrol, firstRegYear := 2020 })).map (·.amount 2025 { kind := "car", engineKw := 200, fuel := .petrol, firstRegYear := 2020 }) == [40788]
#guard (tn25.filter (·.computes 2025 { kind := "motorcycle", engineKw := 15, fuel := .petrol, firstRegYear := 2020 })).map (·.amount 2025 { kind := "motorcycle", engineKw := 15, fuel := .petrol, firstRegYear := 2020 }) == [346]
#guard (tn25.filter (·.computes 2025 { kind := "car", engineKw := 110, fuel := .electric, firstRegYear := 2020 })).isEmpty

end RuGlobal.Other
