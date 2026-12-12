import AtGlobal.Other

/-! # Austria 2026: 5200 motorbezogene Versicherungssteuer (builder B1)

VersStG 1953 § 4 and § 6 are identical in the RIS versions of 1.7.2025 (`at/law/versstg_2025-07-01.html`) and
22.11.2026 (`at/law/2026/versstg_2026-11-22.html`, Fassung vom 22.11.2026; research at 12, reviewer H2, A). Two things
differ from the 2025 family, both written in that text:
* electric cars (§ 6 (1) Z 2 lit. a) owe the tax since 1 April 2025 (§ 12 (1) Z 35, BGBl. I Nr. 7/2025, ausgegeben am
  18.3.2025): an annual premium due after 31 March 2025 gives 12/12 of the annual amount (standard case, no due-date
  input); both 2025 and 2026 families now use `multiplierBp := 100`; 2026 is a whole year as before;
* cars first registered in 2026 (§ 6 (1) Z 2 lit. c sublit. cc): deductions 59 kW and 97 g CO2/km (combined), 59 kW and
  24 g/km (weighted combined, plug-in hybrids); the 2025 family has no rule for them.
Every other rule is the 2025 one, its statute extended with the 2026 citation. -/

namespace AtGlobal.Y2026.Other
open TaxKernel TaxKernel.Global

def ev26 : String :=
  "; 2026: VersStG 1953 § 4, § 6 identical in the RIS Fassung vom 22.11.2026 (at/law/2026/versstg_2026-11-22.html)"

/-- § 6 (1) Z 2 lit. a for the whole of 2026 -/
def evCar : VehicleTax :=
  { name := "Motorbezogene Versicherungssteuer", kinds := ["car"], fuels := [.electric],
    parts := [(.engineKw, AtGlobal.Other.p10atEvKw), (.massKg, AtGlobal.Other.p10atEvKg)],
    multiplierBp := 100,
    statute := "VersStG 1953 § 6 (1) Z 2 lit. a: rein elektrischer Antrieb, kW and own weight; due for every month since 1 April 2025 (§ 12 (1) Z 35, BGBl. I Nr. 7/2025): the whole year" ++ ev26 }

/-- § 6 (1) Z 2 lit. c sublit. cc, first registration 2026: 59 kW, 97 g/km (combined), 24 g/km (weighted combined) -/
def reg26 : List VehicleTax :=
  [AtGlobal.Other.p10atC [.petrol, .diesel, .hybrid, .lpg, .cng, .other] 2026 (AtGlobal.Other.p10atMin5 59)
     (AtGlobal.Other.p10atMin5 97)
     ("VersStG 1953 § 6 (1) Z 2 lit. c sublit. bb, cc: first registration 2026: 0,72 EUR per kW above 59 kW and per g CO2/km above 97 g (at least 5 each), a month" ++ ev26),
   AtGlobal.Other.p10atC [.pluginHybrid] 2026 (AtGlobal.Other.p10atMin5 59) (AtGlobal.Other.p10atMin5 24)
     ("VersStG 1953 § 6 (1) Z 2 lit. c sublit. aa, cc: first registration 2026: 0,72 EUR per kW above 59 kW and per g weighted CO2/km above 24 g (at least 5 each), a month" ++ ev26)]

def app (t : VehicleTax) : VehicleTax := { t with statute := t.statute ++ ev26 }

/-- the 2025 rules after the electric one: lit. c by year of first registration 2021-2025, then lit. b -/
def rest25 : List VehicleTax := AtGlobal.Other.p10atVeh.drop 1

def veh26 : List VehicleTax :=
  evCar :: ((rest25.filter (·.regTo != 2020)).map app ++ reg26 ++ (rest25.filter (·.regTo == 2020)).map app)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Motorbezogene Versicherungssteuer (pass 10)", covers := [.useOfGoods],
     run := fun args g prev =>
       vehicleTaxCharges veh26 g (firstOnly := true) }]

def unsupported26 (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Motorbezogene Versicherungssteuer" veh26 g).isEmpty then ["5200 Motorbezogene Versicherungssteuer: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Motorbezogene Versicherungssteuer" veh26 g).isEmpty then ["5200 Motorbezogene Versicherungssteuer: a vehicle no rule reaches: cars first registered after 2026, cars of 2021-2026 without WLTP CO2 (lit. d), motorcycles, vans, lorries (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.firstRegYear == 2020) then ["5200 motorbezogene Versicherungssteuer: a car first registered in 2020 is taken under lit. b (before 1 October 2020)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 motorbezogene Versicherungssteuer: annual payment of the premium assumed (§ 6 (3) surcharges of 6-10 % not applied); the 6,20 EUR monthly minimum is booked as 74 EUR a year"] else [])

def vEv : Vehicle := { kind := "car", fuel := .electric, engineKw := 80, massKg := 2100, firstRegYear := 2024 }
def vCar25 : Vehicle := { kind := "car", fuel := .petrol, engineKw := 100, co2GKm := 130, firstRegYear := 2025 }
def vCar26 : Vehicle := { vCar25 with firstRegYear := 2026 }
def vPhev26 : Vehicle := { kind := "car", fuel := .pluginHybrid, engineKw := 70, co2GKm := 30, firstRegYear := 2026 }
def vOld : Vehicle := { kind := "car", fuel := .diesel, engineKw := 90, firstRegYear := 2015 }

def first (ts : List VehicleTax) (y : Nat) (v : Vehicle) : Option Int :=
  (ts.filter (·.computes y v)).head?.map (·.amount y v)

-- electric car, 80 kW, 2 100 kg: 105,00 + 342,00 = 447 EUR a year; 2025 and 2026 both full year (annual premium due after 31 March 2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard first veh26 2026 vEv == some 447
#guard first AtGlobal.Other.p10atVeh 2025 vEv == some 447
-- first registration 2026, 100 kW, 130 g: (41 + 33) x 8,64 = 639,36 -> 639; a 2025 registration: (40 + 30) x 8,64 -> 604
#guard first veh26 2026 vCar26 == some 639
#guard first veh26 2026 vCar25 == some 604
#guard first AtGlobal.Other.p10atVeh 2025 vCar25 == some 604
#guard first AtGlobal.Other.p10atVeh 2025 vCar26 == none
-- deduction boundary 59 kW / 97 g: at 64 kW and 102 g the minimum 5 units each (2 x 43,20); one more of each: 2 x 51,84
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard first veh26 2026 { vCar26 with engineKw := 64, co2GKm := 102 } == some 86
#guard first veh26 2026 { vCar26 with engineKw := 65, co2GKm := 103 } == some 103
-- plug-in hybrid 2026, 70 kW, 30 g weighted: (11 + max 5 6) x 8,64 = 146,88 -> 146
#guard first veh26 2026 vPhev26 == some 146
-- lit. b (before 1.10.2020): equal in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard first veh26 2026 vOld == first AtGlobal.Other.p10atVeh 2025 vOld
#guard (first veh26 2026 vOld).isSome
#guard veh26.length == AtGlobal.Other.p10atVeh.length + 2
#guard (veh26.getLast?.map (·.regTo)) == some 2020

end AtGlobal.Y2026.Other
