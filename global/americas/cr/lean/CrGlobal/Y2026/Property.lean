import CrGlobal.Property

/-!
# Costa Rica 2026: impuesto a la propiedad de vehículos (5200), período 2026 (y2026 S3)

Ley 7088 art. 9 d): devengo on 30 September of the year before the período, so the período 2026 uses the tramos in
force on 30 Sep 2025: Decreto 44867 of 8 Jan 2025 arts. 1-2 (Decreto 45469 of 12 Jan 2026 sets those of 2027).
SINALEVI Ley 7088 version v148985; the tables are images, fetched to
(image023 automotores, image024 motocicletas), read by OCR (tesseract) and checked by eye:
* automotores: up to ₡220.000 the minimum ₡23.100; 0,60 % to 3.010.000; 1,80 % to 4.000.000; 2,10 % to 5.010.000;
  2,50 % to 6.010.000; 2,80 % to 10.010.000; 3,15 % to 13.020.000; 3,50 % above (2025: 3.020.000, 4.020.000,
  5.030.000, 6.030.000, 10.050.000, 13.070.000);
* motocicletas: up to ₡1.750.000 the minimum ₡3.000; 0,25 % to 2.200.000; 0,50 % to 4.000.000; 0,75 % to 7.010.000;
  1,00 % to 10.010.000; 1,25 % above (2025: 1.760.000, 2.210.000, 4.020.000, 7.040.000, 10.050.000);
* taxis, buses, heavy goods: ₡9.200 (Decreto 44867 art. 3, as in 2025).
Depreciation (image018, 021, 022) and the deduction for weight and emissions (image026, 027) are the tables of the
2025 model (compared by OCR and by eye). Vehicles first registered by 2025; the age is the período's year less the
first registration year, as in 2025.
-/

namespace CrGlobal.Y2026.Property
open TaxKernel TaxKernel.Global AmerCommon CrGlobal CrGlobal.Property

/-- Decreto 44867 art. 1 (image023): (lower bound, rate bp). -/
def crCarTr26 : List (Int × Int) :=
  [(220000, 60), (3010000, 180), (4000000, 210), (5010000, 250), (6010000, 280), (10010000, 315), (13020000, 350)]
/-- Decreto 44867 art. 2 (image024). -/
def crMotoTr26 : List (Int × Int) := [(1750000, 25), (2200000, 50), (4000000, 75), (7010000, 100), (10010000, 125)]
def crSt26 : String := "Ley 7088 art. 9 f) (Ley 10390; SINALEVI version v148985): tramos of Decreto 44867 of 8 Jan 2025 arts. 1-2, devengo 30 Sep 2025 for the período 2026"

def crCar26 (a : Nat) (kinds : List String) (ded : Bool) : VehicleTax :=
  let r := 10000 - crDepCar.getD a 8710
  let d := if ded then crDed.getD a 0 else 0
  { name := s!"Impuesto a la propiedad de vehículos (período 2026, {kinds.headD "car"}, age {a})", kinds := kinds,
    fuels := crFuels, regTo := 2025, «when» := crAgeWhen a 15, fixed := 23100, parts := [(.value, crTable crCarTr26 r)],
    multiplierBp := 10000 - d,
    statute := crSt26 ++ s!": depreciation {10000 - r} bp, deduction for weight and emissions {d} bp" }

def crMoto26 (a : Nat) : VehicleTax :=
  let r := 10000 - crDepMoto.getD a 8031
  { name := s!"Impuesto a la propiedad de vehículos (período 2026, motorcycle, age {a})", kinds := ["motorcycle"],
    fuels := crFuels, regTo := 2025, «when» := crAgeWhen a 10, fixed := 3000, parts := [(.value, crTable crMotoTr26 r)],
    statute := crSt26 ++ s!" (motorcycles): depreciation {10000 - r} bp" }

def crBus26 : VehicleTax :=
  { name := "Impuesto a la propiedad de vehículos (período 2026, bus)", kinds := ["bus"], regTo := 2025, fixed := 9200,
    statute := crSt26 ++ "; taxis, buses, heavy goods: 2 % of a salario base, ₡9.200 (Decreto 44867 art. 3)" }

def crTs26 : List VehicleTax :=
  (List.range 16).flatMap (fun a => [crCar26 a ["car"] (decide (a ≤ 9)), crCar26 a ["stationWagon", "suv", "van", "pickup", "pickupSingleCab"] false])
  ++ (List.range 11).map crMoto26 ++ [crBus26]

def vehF26 : Family := vehicleTaxFamily "impuesto a la propiedad de vehículos" crTs26

def families : List Family := [vehF26]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if !g.vehicles.isEmpty then ["impuesto a la propiedad de vehículos (CR) 2026: the vehicle's value is read as its value before depreciation (customs or purchase value, art. 9 b)); age = 2026 - first registration year, standing for the age by model year; vehicles first registered in 2026 (devengo at inscription) not computed; electric vehicles not computed (Ley 9518 exemption scale not read; incomplete); the weight-and-emission deduction given to kind car only (automóvil, Ley 9078 art. 2 (8) not read); taxis and heavy goods vehicles (₡9.200) not identified: trucks not computed; used first imports' one-year depreciation pause not applied"] else [])
  ++ vehicleTaxUnknown "impuesto a la propiedad de vehículos" crTs26 g ++ vehicleTaxUnmatched "impuesto a la propiedad de vehículos" crTs26 g

-- the family keeps the 2025 family's name
#guard vehF26.name == CrGlobal.Property.vehF.name
-- the 2025 cases of Property.lean one período later (age 6 / 5) and the same age in 2026
#guard (crCar26 6 ["car"] true).amount 2026 { value := 10000000, firstRegYear := 2020 } == 70123
#guard (crCar26 5 ["car"] true).amount 2026 { value := 10000000, firstRegYear := 2021 } == 85308
#guard (crCar 5 ["car"] true).amount 2025 { value := 10000000, firstRegYear := 2020 } == 85054
#guard (crCar26 5 ["pickup"] false).amount 2026 { value := 10000000, firstRegYear := 2021 } == 87370
#guard (crCar 5 ["pickup"] false).amount 2025 { value := 10000000, firstRegYear := 2020 } == 87110
#guard (crMoto26 2).amount 2026 { value := 3000000, firstRegYear := 2024 } == 4043
#guard (crMoto 2).amount 2025 { value := 3000000, firstRegYear := 2023 } == 4018
-- the moved threshold ₡3.010.000 (2025: 3.020.000), age 1: depreciated value 3.009.999 / 3.014.999
#guard (crCar26 1 ["pickup"] false).amount 2026 { value := 3355629, firstRegYear := 2025 } == 39840
#guard (crCar 1 ["pickup"] false).amount 2025 { value := 3355629, firstRegYear := 2024 } == 39840
#guard (crCar26 1 ["pickup"] false).amount 2026 { value := 3361204, firstRegYear := 2025 } == 39930
#guard (crCar 1 ["pickup"] false).amount 2025 { value := 3361204, firstRegYear := 2024 } == 39870
-- the moved threshold ₡1.750.000 (2025: 1.760.000), motorcycles age 1: depreciated value 1.749.999 / 1.755.000
#guard (crMoto26 1).amount 2026 { value := 2058823, firstRegYear := 2025 } == 3000
#guard (crMoto26 1).amount 2026 { value := 2064706, firstRegYear := 2025 } == 3012
#guard (crMoto 1).amount 2025 { value := 2064706, firstRegYear := 2024 } == 3000
#guard crBus26.fixed == 9200 && crBus26.regTo == 2025

end CrGlobal.Y2026.Property
