import CrGlobal.Pit
import TaxKernel.Global2

/-!
# CR 2025: Property family — no dated statute text reached (grade C)

* Inheritance, gift and wealth taxes (none read): tried not read in this pass; would unlock: the act's 2025 text.

**Pass 15 (2026-11-21), impuesto a la propiedad de vehículos (5200, A):** Ley 7088 art. 9 (as reformed by Ley 10390 of 2 Oct 2023), SINALEVI version 36 of 16 Sep 2024 (`cr/law/ley7088_sinalevi_v144138.json`; tables are images, `cr/law/img36/`, read by OCR and checked by eye). Art. 9 d): devengo at inscription and then on 30 September of the year before the período (1 Jan-31 Dec), so the período 2025 uses the tramos in force on 30 Sep 2024: Decreto 44658 of 16 Sep 2024 (version 37's Decreto 44867 of 8 Jan 2025 sets the slightly lower tramos of the período 2026). Art. 9 f): value depreciated by the yearly table (15 years; motorcycles 10), floor at the last year; I = [M + sum of (VM - L) x T over the tramos] - D, M = 5 % of a salario base (₡23.100; motorcycles 0,65 %, ₡3.000), D = the weight-and-emission deduction on the tax for automóviles up to nine years old (3,84 % ... 1,00 %), +0,1 % for electric automóviles. Taxis, buses, heavy goods: 2 % of a salario base (₡9.200).


**4300 (gap pass 2, 2026-11-22)**: not levied (grade B): Not levied (grade B, gap pass 2, 2026-11-22): the OECD Revenue Statistics detailed table for Costa Rica (DSD_REV_LAC@DF_REVCRI v2.1, sdmx.oecd.org, fetched 2026-11-21 with a plain research user-agent, copy americas/p7t/oecd/CRI.csv): general government heading 4300 (estate, inheritance and gift taxes) = 0.0 in 2021, 2022, 2023 and 2024, no 4310 or 4320 line; Interpretative Guide §52 (4300 = taxes on estates, inheritances and gifts). No estate, inheritance or gift tax is known in the national law. 2025 revenue statistics not yet published.
-/

namespace CrGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon CrGlobal

/-- Ley 7088 art. 9 f): accumulated depreciation by year (bp), vehicles, boats, aircraft (15-year life; image002). -/
def crDepCar : List Int := [0, 1030, 2030, 2980, 3870, 4650, 5330, 5930, 6450, 6900, 7300, 7650, 7960, 8240, 8490, 8710]
/-- motorcycles (10-year life; image004, image006). -/
def crDepMoto : List Int := [0, 1500, 2775, 3859, 4780, 5563, 6229, 6794, 7275, 7684, 8031]
/-- Tramos above the minimum (Decreto 44658 of 16 Sep 2024 arts. 1-2; image008, image010): (lower bound, rate bp). -/
def crCarTr : List (Int × Int) :=
  [(220000, 60), (3020000, 180), (4020000, 210), (5030000, 250), (6030000, 280), (10050000, 315), (13070000, 350)]
def crMotoTr : List (Int × Int) := [(1760000, 25), (2210000, 50), (4020000, 75), (7040000, 100), (10050000, 125)]
/-- Deduction for weight and emissions, automóviles, by age 0-9 (bp; image012, image014); none after nine years. -/
def crDed : List Int := [384, 384, 372, 360, 248, 236, 224, 212, 200, 100]
def crFuels : List VehicleFuel := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other, .unknown]
def crSt : String := "Ley 7088 art. 9 f) (Ley 10390; SINALEVI version of 16 Sep 2024): tramos of Decreto 44658, devengo 30 Sep 2024 for the período 2025"

/-- The tramos on the depreciated value VM = V x r / 10000, written on V: thresholds L x 10000 / r (rounded down: within one colón of the statute), marginal
rate T x r / 10^8 per colón of V, so that the sum is T x (VM - L) per tramo. -/
def crTable (tr : List (Int × Int)) (r : Int) : QtyTable :=
  { steps := tr.map (fun p => ((p.1 * 10000) / r, p.2 * r)), den := 100000000 }

def crAgeWhen (a lastAge : Nat) : List (VehicleAttr × Int × Int) :=
  if a < lastAge then [(.age, (a : Int) - 1, (a : Int))] else [(.age, (a : Int) - 1, VehicleTax.noBound)]

/-- Vehicles first registered by 2024 (período 2025), by age; minimum M = 5 % of a salario base (₡23.100). -/
def crCar (a : Nat) (kinds : List String) (ded : Bool) : VehicleTax :=
  let r := 10000 - crDepCar.getD a 8710
  let d := if ded then crDed.getD a 0 else 0
  { name := s!"Impuesto a la propiedad de vehículos (período 2025, {kinds.headD "car"}, age {a})", kinds := kinds,
    fuels := crFuels, regTo := 2024, «when» := crAgeWhen a 15, fixed := 23100, parts := [(.value, crTable crCarTr r)],
    multiplierBp := 10000 - d,
    statute := crSt ++ s!": depreciation {10000 - r} bp, deduction for weight and emissions {d} bp" }

/-- Motorcycles; minimum 0,65 % of a salario base (₡3.000). -/
def crMoto (a : Nat) : VehicleTax :=
  let r := 10000 - crDepMoto.getD a 8031
  { name := s!"Impuesto a la propiedad de vehículos (período 2025, motorcycle, age {a})", kinds := ["motorcycle"],
    fuels := crFuels, regTo := 2024, «when» := crAgeWhen a 10, fixed := 3000, parts := [(.value, crTable crMotoTr r)],
    statute := crSt ++ s!" (motorcycles): depreciation {10000 - r} bp" }

/-- Ley 9518 art. 13 (SINALEVI v151327): 5-year declining exemption for electric vehicles (100 % year 1, 80 % year 2,
60 % year 3, 40 % year 4, 20 % year 5, 0 % year 6+), written as payable share (bp) by age. -/
def evAgeFactors : List (Int × Int) := [(0, 0), (1, 2000), (2, 4000), (3, 6000), (4, 8000), (5, 10000)]

def evSt : String := "; Ley 9518 art. 13 (SINALEVI v151327): exoneración vehículos eléctricos 100/80/60/40/20 % años 1-5"

/-- Electric cars and light trucks (Ley 7088 art. 9 f) + Ley 9518 art. 13); electric automóviles also get the permanent
0,1 % (10 bp) additional deduction regardless of age ("independientemente de la antigüedad o el modelo"). -/
def crCarEv (a : Nat) (kinds : List String) (isAuto : Bool) : VehicleTax :=
  let r := 10000 - crDepCar.getD a 8710
  let d := (if isAuto then crDed.getD a 0 + 10 else 0)
  { name := s!"Impuesto a la propiedad de vehículos (período 2025, {kinds.headD "car"} electric, age {a})", kinds := kinds,
    fuels := [.electric], regTo := 2024, «when» := crAgeWhen a 15, fixed := 23100, parts := [(.value, crTable crCarTr r)],
    ageFactors := evAgeFactors, multiplierBp := 10000 - d,
    statute := crSt ++ evSt ++ s!": depreciation {10000 - r} bp, deduction {d} bp" }

def crMotoEv (a : Nat) : VehicleTax :=
  let r := 10000 - crDepMoto.getD a 8031
  { name := s!"Impuesto a la propiedad de vehículos (período 2025, motorcycle electric, age {a})", kinds := ["motorcycle"],
    fuels := [.electric], regTo := 2024, «when» := crAgeWhen a 10, fixed := 3000, parts := [(.value, crTable crMotoTr r)],
    ageFactors := evAgeFactors,
    statute := crSt ++ evSt ++ s!" (motorcycles): depreciation {10000 - r} bp" }

/-- Taxis and buses: 2 % of a salario base (₡9.200, Ley 7088 art. 9 f, Decreto 44658 art. 3). -/
def crBus : VehicleTax :=
  { name := "Impuesto a la propiedad de vehículos (período 2025, bus)", kinds := ["bus", "taxi"], fuels := crFuels, regTo := 2024, fixed := 9200,
    statute := crSt ++ "; taxis, buses, heavy goods: 2 % of a salario base, ₡9.200" }

def crBusEv : VehicleTax :=
  { name := "Impuesto a la propiedad de vehículos (período 2025, bus electric)", kinds := ["bus", "taxi"], fuels := [.electric], regTo := 2024, fixed := 9200,
    ageFactors := evAgeFactors,
    statute := crSt ++ evSt ++ "; taxis, buses: 2 % of a salario base, ₡9.200" }

/-- Heavy goods vehicles (Ley 9078 art. 2 inc. 127: carga pesada >= 8 000 kg): 2 % of a salario base (₡9.200). -/
def crHeavyTruck : VehicleTax :=
  { name := "Impuesto a la propiedad de vehículos (período 2025, truck heavy)", kinds := ["truck"], fuels := crFuels,
    regTo := 2024, «when» := [(.massKg, 7999, VehicleTax.noBound)], fixed := 9200,
    statute := crSt ++ "; Ley 9078 art. 2 inc. 127 (carga pesada >= 8 t): 2 % of a salario base, ₡9.200" }

def crHeavyTruckEv : VehicleTax :=
  { name := "Impuesto a la propiedad de vehículos (período 2025, truck heavy electric)", kinds := ["truck"], fuels := [.electric],
    regTo := 2024, «when» := [(.massKg, 7999, VehicleTax.noBound)], fixed := 9200, ageFactors := evAgeFactors,
    statute := crSt ++ evSt ++ "; Ley 9078 art. 2 inc. 127 (carga pesada >= 8 t): 2 % of a salario base, ₡9.200" }

/-- Light goods trucks (Ley 9078 art. 2 inc. 126: carga liviana < 8 000 kg): standard Ley 7088 progressive value scale. -/
def crLightTruck (a : Nat) : VehicleTax :=
  { crCar a ["truck"] false with
    name := s!"Impuesto a la propiedad de vehículos (período 2025, truck light, age {a})",
    «when» := crAgeWhen a 15 ++ [(.massKg, -1, 7999)],
    statute := crSt ++ s!"; Ley 9078 art. 2 inc. 126 (carga liviana < 8 t): depreciation {crDepCar.getD a 8710} bp" }

def crLightTruckEv (a : Nat) : VehicleTax :=
  { crCarEv a ["truck"] false with
    name := s!"Impuesto a la propiedad de vehículos (período 2025, truck light electric, age {a})",
    «when» := crAgeWhen a 15 ++ [(.massKg, -1, 7999)],
    statute := crSt ++ evSt ++ s!"; Ley 9078 art. 2 inc. 126 (carga liviana < 8 t): depreciation {crDepCar.getD a 8710} bp" }

def crTs : List VehicleTax :=
  (List.range 16).flatMap (fun a => [
    crCar a ["car"] (decide (a ≤ 9)),
    crCar a ["stationWagon", "suv", "van", "pickup", "pickupSingleCab"] false,
    crCarEv a ["car"] true,
    crCarEv a ["stationWagon", "suv", "van", "pickup", "pickupSingleCab"] false,
    crLightTruck a, crLightTruckEv a])
  ++ (List.range 11).flatMap (fun a => [crMoto a, crMotoEv a])
  ++ [crBus, crBusEv, crHeavyTruck, crHeavyTruckEv]

def vehF : Family := vehicleTaxFamily "impuesto a la propiedad de vehículos" crTs

def families : List Family := [vehF]

def absent : List Absent :=
  [{ oecd := .estate, why := "Not levied in 2025 (owncr, A): Ley 7092 (SINALEVI v83/148972, Vigente) art. 6 e) (\"no se considerarán ingresos afectos a este impuesto, las herencias, los legados y los bienes gananciales\") and art. 28 bis inc. 10 (\"Las herencias, los legados y las donaciones respecto de sus perceptores y del donante\"), with no separate estate, inheritance or gift tax statute; corroborated by OECD Revenue Statistics CRI.csv (heading 4300 = 0.0, 2021–2024)." },
   { oecd := .wealth, why := "Not levied in 2025 (owncr, A): Constitución Política de Costa Rica art. 121 inc. 13 (SINALEVI v147492: exclusive legislative power to establish national taxes); no statute levies a recurrent tax on net wealth (Ley 8683 Impuesto Solidario applies only to residential real-estate construction > CRC 145M and is classified under 4100); corroborated by OECD Revenue Statistics CRI.csv (heading 4200 = 0.0, 2021–2024)." },
   { oecd := .propertyOther, why := "Not levied in 2025 (owncr, B): OECD Revenue Statistics CRI.csv (DSD_REV_LAC@DF_REVCRI v2.1, general government S13, heading 4500 = 0.0 in 2021–2024); no non-recurrent property tax statute identified." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := (if !g.vehicles.isEmpty then ["impuesto a la propiedad de vehículos (CR): the vehicle's value is read as its value before depreciation (customs or purchase value, art. 9 b)); age = 2025 - first registration year, standing for the age by model year; vehicles first registered in 2025 (devengo at inscription) not computed; electric vehicles use Ley 9518 art. 13 5-year declining exemption (100/80/60/40/20 % by age) plus Ley 7088 art. 9 f) permanent 0,1 % car deduction; the weight-and-emission deduction given to kind car only (automóvil, Ley 9078 art. 2 (8) not read); trucks split by Ley 9078 art. 2 inc. 126/127 at 8 000 kg (carga pesada >= 8 t pays ₡9.200; carga liviana < 8 t uses value scale; massKg required); used first imports' one-year depreciation pause not applied"] else []) ++ vehicleTaxUnknown "impuesto a la propiedad de vehículos" crTs g ++ vehicleTaxUnmatched "impuesto a la propiedad de vehículos" crTs g

-- car first registered 2020 (age 5, depreciation 46,5 %), value 10.000.000: VM 5.350.000; 23.100 + 16.800 + 18.000 + 21.210 + 8.000 = 87.110; less 2,36 % = 85.054
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (crCar 5 ["car"] true).amount 2025 { value := 10000000, firstRegYear := 2020 } == 85054
-- same value, kind pickup (no deduction): 87.110
#guard (crCar 5 ["pickup"] false).amount 2025 { value := 10000000, firstRegYear := 2020 } == 87110
-- motorcycle first registered 2023 (age 2, 27,75 %), 3.000.000: VM 2.167.500; 3.000 + 0,25 % x 407.500 = 1.018 -> 4.018
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (crMoto 2).amount 2025 { value := 3000000, firstRegYear := 2023 } == 4018

-- EV 2025 guards (Ley 9518 art. 13 + Ley 7088 art. 9 f) 0,1 % electric car deduction):
-- EV car age 5 (0 % EV exemption, 236+10=246 bp deduction): 87.110 * (10000 - 246) / 10000 = 84.967
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (crCarEv 5 ["car"] true).amount 2025 { value := 10000000, firstRegYear := 2020, fuel := .electric } == 84967
-- EV bus age 1 (80 % exempt -> 20 % of 9.200 = 1.840), age 5 (0 % exempt -> 9.200)
#guard crBusEv.amount 2025 { firstRegYear := 2024, fuel := .electric } == 1840
#guard crBusEv.amount 2025 { firstRegYear := 2020, fuel := .electric } == 9200
-- EV motorcycle age 2 (60 % exempt -> 40 % of 4.018 = 1.607)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (crMotoEv 2).amount 2025 { value := 3000000, firstRegYear := 2023, fuel := .electric } == 1607

-- Ley 9078 art. 2 inc. 126/127 & Ley 7088 art. 9 f) truck guards (2025): heavy >= 8000 kg -> 9200; light < 8000 kg -> value scale
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard crHeavyTruck.amount 2025 { firstRegYear := 2020, massKg := 8000 } == 9200
#guard crHeavyTruckEv.amount 2025 { firstRegYear := 2024, massKg := 12000, fuel := .electric } == 1840
#guard (crLightTruck 5).amount 2025 { value := 10000000, firstRegYear := 2020, massKg := 7999 } == 87110
#guard crBus.amount 2025 { kind := "taxi", firstRegYear := 2020 } == 9200

end CrGlobal.Property
