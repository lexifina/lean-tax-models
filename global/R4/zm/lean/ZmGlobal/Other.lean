import R4Common
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # ZM 2025 & 2026: Other (P3-P7; updated by ownzm for Road Traffic (Amendment) Act No. 49 of 2021)

Motor vehicle licence tax ('road tax': motor vehicles by manufacturer's gross weight, motor-cycles; in fee units):
* Road Traffic Act, 2002 (Act No. 11 of 2002) s. 42 (1) and Second Schedule as repealed and replaced by Road Traffic
  (Amendment) Act No. 49 of 2021 s. 2 (assent 29 Dec 2021, in operation 1 Jan 2022; official Parliament of Zambia PDF
  held `owners/ZM/law/acts/zm_node9983_Act%20The%20Road%20Traffic%202021.pdf`, sha256
  `3a0cd37ab7d7cecd0021109f8ae7a8896b57ec846f2c9238f0c178aeb18110fb`):
  - Item 3: `"For every motor-cycle ... 183.70"` fee units;
  - Item 4: `"For every motor vehicle, if the manufacturer's gross weight—"`
    `(a) does not exceed 800kg 1,100.00; (b) >800-1000kg 1,283.37; (c) >1000-1200kg 1,466.63; (d) >1200-1400kg 1,650.00;`
    `(e) >1400-1600kg 1,833.37; (f) >1600-2000kg 2,016.63; (g) >2000-4000kg 2,292.63; (h) >4000-6000kg 2,566.63;`
    `(i) >6000-9000kg 2,933.37; (j) >9000-12000kg 3,300.00; (k) >12000-15000kg 3,666.63; (l) >15000-17000kg 4,583.37;`
    `(m) >17000-20000kg 5,958.37; (n) exceeds 20000kg 13,750.00` fee units.
* Road Traffic (Amendment) Act No. 8 of 2022 (assent 9 Aug 2022, held `owners/ZM/law/acts/zm_node10311_Road%20Traffic%20%28Amendment%20Act%2C%202022.pdf`,
  sha256 `022701e9542a4cdd83629dc90e8d66b0aa233e535b7471e2cd0f48bcd2e6bda3`): amends s. 42 only by repealing subsections (3)-(4);
  Second Schedule untouched. No 2023-2026 Road Traffic amendment Act on Parliament of Zambia Acts index or ZambiaLII (checked 2026-11-27).
* Fee unit K0.40 ("forty ngwee") from 19 April 2024: Fees and Fines (Fee and Penalty Unit Value) (Amendment) Regulations, 2024
  (SI 25 of 2024, held `R4/fetch/p17/zm_si2024_25_fee_unit.pdf`); no later fee-unit SI on ZambiaLII (checked 2026-11-27).
* Kwacha amounts = `floor(fee_units * 0.40)` (same whole-Kwacha rounding down as carbon surtax):
  motorcycle 73 (73.48); motor vehicles 440 / 513 / 586 / 660 / 733 / 806 / 917 / 1026 / 1173 / 1320 / 1466 / 1833 / 2383 / 5500.
  Government/farm/dealer licences and half-yearly (55 %) / quarterly (30 %) licences not separately modelled. -/

namespace ZmGlobal
open TaxKernel TaxKernel.Global


def roadTaxTaxes : List VehicleTax :=
  [ { name := "Motor vehicle licence tax (motor vehicle, by manufacturer's gross weight)",
      kinds := [.car, .van, .truck, .bus],
      parts := [(.massKg, QtyTable.ofCeilings
        [(800, 440), (1000, 513), (1200, 586), (1400, 660), (1600, 733), (2000, 806),
         (4000, 917), (6000, 1026), (9000, 1173), (12000, 1320), (15000, 1466),
         (17000, 1833), (20000, 2383)] 5500)],
      proRata := false,
      statute := "Road Traffic Act 2002 s. 42 & Second Schedule item 4 as substituted by Act No. 49 of 2021 s. 2 (unchanged by Act 8/2022 & 2023-2026 Acts): 1,100 to 13,750 fee units by manufacturer's gross weight (14 bands), fee unit K0.40 (SI 25 of 2024)" },
    { name := "Motor vehicle licence tax (motor-cycle)",
      kinds := [.motorcycle],
      fixed := 73,
      proRata := false,
      statute := "Road Traffic Act 2002 s. 42 & Second Schedule item 3 as substituted by Act No. 49 of 2021 s. 2: 183.70 fee units x K0.40 (SI 25 of 2024) = K73.48 (rounded down to K73)" } ]

def roadTax : Family :=
  vehicleTaxFamily "Motor vehicle licence tax ('road tax': private motor cars by net weight, motor-cycles; in fee units)" roadTaxTaxes

def roadTaxT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t0\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t0\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"massKg\": 1100, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((roadTax.run [] roadTaxT0 []).map (·.due)) == [586]
def roadTaxT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 400000, \"massKg\": 1700, \"fuel\": \"diesel\", \"firstRegYear\": 2021}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((roadTax.run [] roadTaxT1 []).map (·.due)) == [806]
def roadTaxT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t2\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t2\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"motorcycle\", \"value\": 30000, \"fuel\": \"petrol\", \"firstRegYear\": 2022}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((roadTax.run [] roadTaxT2 []).map (·.due)) == [73]
def roadTaxT4 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t4\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t4\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"truck\", \"value\": 900000, \"massKg\": 25000, \"fuel\": \"diesel\", \"firstRegYear\": 2022}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((roadTax.run [] roadTaxT4 []).map (·.due)) == [5500]
def roadTaxT3 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t3\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t3\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((roadTax.run [] roadTaxT3 []).map (·.due)) == []

/-! ## Carbon emission surtax (5200; upgraded to Grade A by ownzm, 2025 & 2026)
Customs and Excise Act (Cap. 322) s. 77 & Fourth Schedule Part II (A) ("Surtax Tariff on Motor Vehicle Emissions"):
* Act No. 18 of 2015 s. 4 (held `owners/ZM/law/acts/zm_node4885_cea18_2015.pdf`), Act No. 47 of 2016 s. 5 (`zm_node6198`),
  Act No. 19 of 2018 s. 6 (`zm_node7848`), Act No. 16 of 2019 s. 11 (`zm_node8270`), Act No. 21 of 2020 ss. 4 & 19 (b)
  (`zm_node8672`), Act No. 45 of 2021 s. 3 (`R4/fetch/zm9/zm_act_9975.txt`), and Act No. 25 of 2022 s. 13 & Appendix III
  (`R4/fetch/zm9/zm_act_10829.txt`, lines 353-371):
  - Schedule rates: `Motor Cycles 616`; `0-1500cc 616`; `1501-2000cc 1232`; `2001-3000cc 1760`; `3001cc and above 2420`
    fee units (excluding vehicles propelled by non-pollutant energy sources, ambulances and prison vans).
  - Corroborated verbatim in ZRA 2023 Budget Highlights §5.2.3 ("Increase Carbon Emission Surtax on motor vehicles and motor
    cycles of various engine capacities by 10 percent") and ZRA 2026 Customs Tariff Book p. 540 (PDF sha256 `4e625caf...`).
  - Verified unchanged by Act No. 25 of 2023 (`zm_act_11548`), Act No. 24 of 2024 (`zm_act_12092`), Act No. 11 of 2025
    (`zm_cea11_2025`), and Act No. 18 of 2025 (`zm_cea18_2025`).
  - Fee unit K0.40 (SI 25 of 2024): 616 / 1232 / 1760 / 2420 fee units = K246.40 / K492.80 / K704 / K968 (rounded down:
    246, 492, 704, 968; motorcycles 616 fee units = K246). Electric and hydrogen vehicles (including electric motorcycles)
    are exempt. Note: s. 77 (2) (Act 19/2018 s. 6 (b)) sets domestic registered vehicles at one half of Part II (A) while
    Act 21/2020 s. 19 (b) retitled column 4 "Surtax Rate Per Quarter"; kept at the table figures pending an official
    RTSA/ZRA annual Kwacha schedule confirming the domestic-half vs per-quarter interaction. -/
def carbonTaxes : List VehicleTax :=
  [ { name := "Carbon emission surtax on motor vehicles",
      kinds := [.car, .van, .truck, .bus],
      fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other],
      parts := [(.engineCcm, QtyTable.ofCeilings [(1500, 246), (2000, 492), (3000, 704)] 968)],
      proRata := false,
      statute := "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part II (A) (Act No. 25 of 2022 s. 13 & App. III; unchanged by Acts 25/2023, 24/2024, 11/2025, 18/2025; ZRA 2026 Customs Tariff Book p. 540): 616 / 1232 / 1760 / 2420 fee units by engine capacity, fee unit K0.40 (SI 25 of 2024)" },
    { name := "Carbon emission surtax on motorcycles",
      kinds := [.motorcycle],
      fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other],
      fixed := 246,
      proRata := false,
      statute := "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part II (A) (Act No. 25 of 2022 s. 13 & App. III; ZRA 2023 Budget Highlights §5.2.3; ZRA 2026 Customs Tariff Book p. 540): Motor Cycles 616 fee units x K0.40 (SI 25 of 2024) = K246.40 (rounded down to K246; electric/hydrogen exempt)" } ]

def carbon : Family :=
  vehicleTaxFamily "Carbon emission surtax on motor vehicles (annual, by engine capacity)" carbonTaxes

-- both sides of every band (1500/1501, 2000/2001, 3000/3001 cc); electric, motor-cycle: none; no capacity: listed
def carbonT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c0\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c0\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"engineCcm\": 1500, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT0 []).map (·.due)) == [246]
def carbonT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"engineCcm\": 1501, \"fuel\": \"diesel\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT1 []).map (·.due)) == [492]
def carbonT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c2\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c2\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"engineCcm\": 2000, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT2 []).map (·.due)) == [492]
def carbonT3 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c3\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c3\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"truck\", \"value\": 150000, \"engineCcm\": 2001, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT3 []).map (·.due)) == [704]
def carbonT4 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c4\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c4\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"bus\", \"value\": 150000, \"engineCcm\": 3000, \"fuel\": \"diesel\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT4 []).map (·.due)) == [704]
def carbonT5 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c5\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c5\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"engineCcm\": 3001, \"fuel\": \"diesel\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT5 []).map (·.due)) == [968]
def carbonT6 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c6\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c6\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"engineCcm\": 1800, \"fuel\": \"electric\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT6 []).map (·.due)) == []
def carbonT7 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c7\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c7\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"motorcycle\", \"value\": 150000, \"engineCcm\": 125, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT7 []).map (·.due)) == [246]
def carbonT7e : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c7e\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c7e\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"motorcycle\", \"value\": 150000, \"engineCcm\": 125, \"fuel\": \"electric\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT7e []).map (·.due)) == []
def carbonT8 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c8\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c8\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((carbon.run [] carbonT8 []).map (·.due)) == []
#guard (vehicleTaxUnknown "Carbon emission surtax on motor vehicles (annual, by engine capacity)" carbonTaxes carbonT8).length == 1
#guard (vehicleTaxUnknown "Carbon emission surtax on motor vehicles (annual, by engine capacity)" carbonTaxes carbonT6).length == 0

/-! ## Presumptive tax on public service vehicles for the carriage of persons (ITA Cap. 323 s. 64A (1)-(1A) & Ninth Schedule Part I)
* 2025: Income Tax (Amendment) Act No. 22 of 2024 s. 14 (a) (in operation 1 Jan 2025; held `R4/fetch/zm9/zm_act_12097.pdf`,
  sha256 `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`, p. 366), Ninth Schedule Part I:
  64+ seater K15,552; 50-63 seater K12,960; 36-49 seater K10,368; 22-35 seater K7,776; 18-21 seater K5,184;
  12-17 seater K2,592; below 12 seater (including taxis) K1,296 per vehicle per annum.
* 2026: Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 7 (a) (inserting s. 64A (1A): `"Subsection (1) shall not apply
  to income earned from a public service vehicle for the carriage of persons with a seating capacity of fifty seats and above."`)
  & s. 16 (a) (substituting Ninth Schedule Part I; in operation 1 Jan 2026; held `R4/zm/law/zm_ita17_2025.pdf`, sha256
  `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`, pp. 271 & 274; corroborated by ZRA 2026 Budget Highlights §1.2.1):
  50+ seater excluded from Part I presumptive tax (0 under Part I; income subject to Turnover Tax / CIT); bands below 50 seats
  unchanged (36-49 K10,368; 22-35 K7,776; 18-21 K5,184; 12-17 K2,592; below 12 incl. taxis K1,296).
* Triggers ONLY on explicit PSV vehicle assets (`vehicleKind == "taxi"`, or `publicServiceVehicle = true` / `psv = true` /
  `commercialUse == "psv"` with `seatingCapacity` or `seats > 0`); private vehicles are untouched. -/
def psvTaxAmount (is2026 : Bool) (seats : Int) : Int :=
  if seats < 12 then 1296
  else if seats ≤ 17 then 2592
  else if seats ≤ 21 then 5184
  else if seats ≤ 35 then 7776
  else if seats ≤ 49 then 10368
  else if is2026 then 0
  else if seats ≤ 63 then 12960
  else 15552

def psvCharges (is2026 : Bool) (g : CanonGlobal) : List Charge :=
  let oecd : Oecd := if g.entity == .company then .cit else .pit
  let st :=
    if is2026 then
      "Income Tax Act Cap. 323 s. 64A (1)-(1A) & Ninth Schedule Part I (Act No. 17 of 2025 ss. 7 (a), 16 (a), in operation 1 Jan 2026): annual presumptive tax on PSVs <50 seats (K1,296 to K10,368); 50+ seaters excluded from Part I"
    else
      "Income Tax Act Cap. 323 s. 64A (1) & Ninth Schedule Part I (Act No. 22 of 2024 s. 14 (a), in operation 1 Jan 2025): annual presumptive tax on PSVs by seating capacity (K1,296 to K15,552)"
  ((TaxKernel.K.«assets».arr g.raw).toList.zipIdx).filterMap fun (a, i) =>
    if TaxKernel.K.«kind».str a "" != "vehicle" then none else
    let vk := TaxKernel.K.«vehicleKind».str a ""
    let isPsv := vk == "taxi" || TaxKernel.K.«publicServiceVehicle».bool a false || TaxKernel.K.«psv».bool a false ||
                 TaxKernel.K.«commercialUse».str a "" == "psv"
    if !isPsv then none else
    let seats := max (TaxKernel.K.«seatingCapacity».int a 0) (TaxKernel.K.«seats».int a 0)
    if vk != "taxi" && seats ≤ 0 then none else
    let due := psvTaxAmount is2026 seats
    if due ≤ 0 then none else
    let lbl := if vk.isEmpty then "psv" else vk
    some (flatCharge oecd "Presumptive tax on public service vehicle (Ninth Schedule Part I)" due
      (base := seats) (bearer := .entity) (event := s!"vehicle {i + 1} ({lbl}, {seats} seats)") (statute := st))

def psvPresumptive : Family :=
  { name := "1100 Presumptive tax on public service vehicles for the carriage of persons (Ninth Schedule Part I)",
    covers := [],
    run := fun _ g _ => psvCharges false g }

def psvPresumptive26 : Family :=
  { name := "1100 Presumptive tax on public service vehicles for the carriage of persons (Ninth Schedule Part I, 2026)",
    covers := [],
    run := fun _ g _ => psvCharges true g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard psvTaxAmount false 4 == 1296
#guard psvTaxAmount false 12 == 2592
#guard psvTaxAmount false 20 == 5184
#guard psvTaxAmount false 30 == 7776
#guard psvTaxAmount false 49 == 10368
#guard psvTaxAmount false 50 == 12960
#guard psvTaxAmount false 64 == 15552
#guard psvTaxAmount true 49 == 10368
#guard psvTaxAmount true 50 == 0
#guard psvTaxAmount true 64 == 0
#guard ((psvPresumptive.run [] carbonT4 []).map (·.due)) == []
def psvT_taxi : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"pt1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"pt1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 0}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"taxi\", \"value\": 80000}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((psvPresumptive.run [] psvT_taxi []).map (·.due)) == [1296]
#guard ((psvPresumptive26.run [] psvT_taxi []).map (·.due)) == [1296]
def psvT_bus55 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"pt2\", \"schema\": \"global/2.0\", \"year\": 2025, \"entity\": \"company\", \"company\": {\"profit\": 0}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"bus\", \"publicServiceVehicle\": true, \"seatingCapacity\": 55, \"value\": 900000}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((psvPresumptive.run [] psvT_bus55 []).map (·.due)) == [12960]
#guard ((psvPresumptive26.run [] psvT_bus55 []).map (·.due)) == []

/-! ## Motor vehicle excise duty at registration / acquisition (5121; Second Schedule heading 14, 2025 & 2026)
Customs and Excise Act (Cap. 322) s. 76 & Second Schedule heading 14 (verified verbatim in ZRA 2026 Customs Tariff Book
Second Schedule pp. 459-460, `owners/ZM/law/zra/Customs-Tariff-Book-2026-Second-Schedule.txt`):
* Heading 14 (1) (`Ex.87.02`, Act No. 25 of 2022): `"Motor vehicles for the transport of ten but not more than fourteen
  persons including the driver"` -> `25 %` (buses with >14 seats excluded: `0 %`).
* Heading 14 (2) (`87.03`): `"Motor Cars and other motor vehicles principally designed for the transport of persons
  (Other than those of heading 87.02) including station wagon and racing cars"`:
  - Petrol (`8703.21.90` <=1000cc, `8703.22.90` 1001-1500cc) & diesel (`8703.31.90` <=1500cc): `20 %`.
  - Petrol (`8703.23.90` 1501-3000cc, `8703.24.90` >3000cc) & diesel (`8703.32.90` 1501-2500cc, `8703.33.90` >2500cc): `30 %`.
  - Hybrid & plug-in hybrid (`8703.40`, `8703.50`, `8703.60`, `8703.70`):
    * **2025**: `25 %` per Customs and Excise (Amendment) Act No. 25 of 2023 s. 15 & Appendix II (e)
      (held `R4/fetch/zm9/zm_act_11548.pdf`, sha256 `4984b6f3adcb93dedc7ef88655f1f9af140bbf14ea8fd7f13ef60c26f55d0900`, p. 438:
      `"heading 14, in the Duty Rate Column opposite subheadings 8703.40.90; 8703.50.90; 8703.60.90 and 8703.70.90, by the
      deletion of the figure '30%' and the substitution therefor of the figure '25%'"`);
    * **2026**: `15 %` per Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 s. 12 & Appendix II (c) (in operation
      1 Jan 2026; held `R4/zm/law/zm_cea18_2025.pdf`, sha256 `8509ebfa38764005fabc8074d287096e4ec809166829222f1a343cb939c4970a`,
      p. 287: replaces `8703.40/50/60/70.90` with `.19/.29/.39` at `15%`).
  - Pure electric (`8703.80`) & hydrogen cars: `0 %` (omitted from Second Schedule heading 14).
  - Other motor cars (`8703.90.90`, e.g. LPG/CNG/other): `30 %`.
* Heading 14 (3) (`8704.21.00`-`8704.90.90`): `"Motor Vehicles for Transport of goods"` (`"van"`, `"truck"`): `10 %`
  (pure electric goods vehicles `8704.60` omitted from heading 14 (3) -> `0 %`).
* Applies once on new registration / acquisition (`occasion := .registration`, i.e. `registeredThisYear = true` or
  `firstRegYear == year`); existing vehicles not registered in the tax year are unaffected (`selects25` requires `v.newReg`).
  Used-vehicle Third Schedule specific Kwacha surtax/excise schedules (vehicles 2-5 yrs / >5 yrs) are not separately modelled. -/
def vehicleExciseTaxes (hybridBp : Int) (hybridStatute : String) : List VehicleTax :=
  [ { name := "Motor vehicle excise duty (10-14 seat passenger bus, Ex. 87.02, 25 %)",
      oecd := .excise, occasion := .registration, kinds := [.bus],
      when := [(.seats, 9, 14)],
      parts := [(.value, QtyTable.perUnit 2500 10000)],
      proRata := false,
      statute := "Customs and Excise Act Cap. 322 s. 76 & Second Schedule heading 14 (1) (Ex. 87.02; Act No. 25 of 2022; ZRA 2026 Customs Tariff Book p. 459): 25 % for 10-14 seat passenger vehicles" },
    { name := "Motor vehicle excise duty (>14 seat bus, excluded from Second Schedule heading 14)",
      oecd := .excise, occasion := .registration, kinds := [.bus],
      when := [(.seats, 14, VehicleTax.noBound)],
      fixed := 0, proRata := false,
      statute := "Customs and Excise Act Cap. 322 Second Schedule heading 14 (1) (Ex. 87.02 applies only to 10-14 seats; buses >14 seats exempt 0 %)" },
    { name := "Motor vehicle excise duty (petrol/diesel car <=1500cc, 8703.21/.22/.31, 20 %)",
      oecd := .excise, occasion := .registration, kinds := [.car],
      fuels := [.petrol, .diesel],
      when := [(.engineCcm, -1, 1500)],
      parts := [(.value, QtyTable.perUnit 2000 10000)],
      proRata := false,
      statute := "Customs and Excise Act Cap. 322 s. 76 & Second Schedule heading 14 (2) (8703.21.90, 8703.22.90, 8703.31.90; ZRA 2026 Customs Tariff Book p. 459): 20 % for <=1500cc petrol/diesel cars" },
    { name := "Motor vehicle excise duty (petrol/diesel car >1500cc, 8703.23/.24/.32/.33, 30 %)",
      oecd := .excise, occasion := .registration, kinds := [.car],
      fuels := [.petrol, .diesel],
      when := [(.engineCcm, 1500, VehicleTax.noBound)],
      parts := [(.value, QtyTable.perUnit 3000 10000)],
      proRata := false,
      statute := "Customs and Excise Act Cap. 322 s. 76 & Second Schedule heading 14 (2) (8703.23.90, 8703.24.90, 8703.32.90, 8703.33.90; ZRA 2026 Customs Tariff Book p. 459): 30 % for >1500cc petrol/diesel cars" },
    { name := s!"Motor vehicle excise duty (hybrid motor car, 8703.40-70, {hybridBp / 100} %)",
      oecd := .excise, occasion := .registration, kinds := [.car],
      fuels := [.hybrid, .pluginHybrid],
      parts := [(.value, QtyTable.perUnit hybridBp 10000)],
      proRata := false,
      statute := hybridStatute },
    { name := "Motor vehicle excise duty (electric/hydrogen motor car, 8703.80, exempt 0 %)",
      oecd := .excise, occasion := .registration, kinds := [.car],
      fuels := [.electric, .hydrogen],
      fixed := 0, proRata := false,
      statute := "Customs and Excise Act Cap. 322 Second Schedule heading 14 (2) (8703.80 electric motor cars omitted from Second Schedule: 0 % excise)" },
    { name := "Motor vehicle excise duty (other motor car, 8703.90.90, 30 %)",
      oecd := .excise, occasion := .registration, kinds := [.car],
      fuels := [.lpg, .cng, .other],
      parts := [(.value, QtyTable.perUnit 3000 10000)],
      proRata := false,
      statute := "Customs and Excise Act Cap. 322 s. 76 & Second Schedule heading 14 (2) (8703.90.90; ZRA 2026 Customs Tariff Book p. 460): 30 %" },
    { name := "Motor vehicle excise duty (goods transport vehicle, 8704.21-90, 10 %)",
      oecd := .excise, occasion := .registration, kinds := [.van, .truck],
      fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other],
      parts := [(.value, QtyTable.perUnit 1000 10000)],
      proRata := false,
      statute := "Customs and Excise Act Cap. 322 s. 76 & Second Schedule heading 14 (3) (8704.21.00-8704.90.90; ZRA 2026 Customs Tariff Book p. 460): 10 % on goods transport vehicles" },
    { name := "Motor vehicle excise duty (electric/hydrogen goods vehicle, 8704.60, exempt 0 %)",
      oecd := .excise, occasion := .registration, kinds := [.van, .truck],
      fuels := [.electric, .hydrogen],
      fixed := 0, proRata := false,
      statute := "Customs and Excise Act Cap. 322 Second Schedule heading 14 (3) (8704.60 electric goods vehicles omitted from Second Schedule: 0 % excise)" } ]

def vehicleExciseTaxes25 : List VehicleTax :=
  vehicleExciseTaxes 2500
    "Customs and Excise Act Cap. 322 s. 76 & Second Schedule heading 14 (2) (8703.40.90-8703.70.90; Act No. 25 of 2023 s. 15 & App. II (e)): 25 % for hybrid motor cars (2025)"

def vehicleExciseTaxes26 : List VehicleTax :=
  vehicleExciseTaxes 1500
    "Customs and Excise Act Cap. 322 s. 76 & Second Schedule heading 14 (2) (8703.40.19-8703.70.39; Act No. 18 of 2025 s. 12 & App. II (c), from 1 Jan 2026): 15 % for hybrid motor cars (2026)"

def vehicleExcise : Family :=
  { name := "5121 Excise duty on motor vehicles (Second Schedule heading 14)",
    covers := [],
    run := fun _ g _ => vehicleTaxCharges vehicleExciseTaxes25 g true }

def vehicleExcise26 : Family :=
  { name := "5121 Excise duty on motor vehicles (Second Schedule heading 14)",
    covers := [],
    run := fun _ g _ => vehicleTaxCharges vehicleExciseTaxes26 g true }

private def vehExcT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- Fix 70 guards: Second Schedule heading 14 motor vehicle excise (2025 & 2026)
-- Petrol car <=1500cc: 20 %; >1500cc: 30 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((vehicleExcise.run [] (vehExcT "{\"id\":\"ve1\",\"year\":2025,\"household\":{\"id\":\"ve1\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"fuel\":\"petrol\",\"engineCcm\":1500,\"value\":200000,\"registeredThisYear\":true}]}") []).map (·.due)) == [40000]
#guard ((vehicleExcise.run [] (vehExcT "{\"id\":\"ve2\",\"year\":2025,\"household\":{\"id\":\"ve2\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"fuel\":\"diesel\",\"engineCcm\":2000,\"value\":200000,\"registeredThisYear\":true}]}") []).map (·.due)) == [60000]
-- Hybrid car: 25 % in 2025 (Act 25/2023) -> 15 % in 2026 (Act 18/2025)
#guard ((vehicleExcise.run [] (vehExcT "{\"id\":\"ve3\",\"year\":2025,\"household\":{\"id\":\"ve3\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"fuel\":\"hybrid\",\"value\":200000,\"registeredThisYear\":true}]}") []).map (·.due)) == [50000]
#guard ((vehicleExcise26.run [] (vehExcT "{\"id\":\"ve3b\",\"year\":2026,\"household\":{\"id\":\"ve3b\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"fuel\":\"hybrid\",\"value\":200000,\"registeredThisYear\":true}]}") []).map (·.due)) == [30000]
-- Electric car: 0 %; goods truck: 10 %; electric van: 0 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((vehicleExcise.run [] (vehExcT "{\"id\":\"ve4\",\"year\":2025,\"household\":{\"id\":\"ve4\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"fuel\":\"electric\",\"value\":200000,\"registeredThisYear\":true}]}") []).map (·.due)) == [0]
#guard ((vehicleExcise.run [] (vehExcT "{\"id\":\"ve5\",\"year\":2025,\"household\":{\"id\":\"ve5\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"truck\",\"fuel\":\"diesel\",\"value\":300000,\"registeredThisYear\":true}]}") []).map (·.due)) == [30000]
#guard ((vehicleExcise.run [] (vehExcT "{\"id\":\"ve5e\",\"year\":2025,\"household\":{\"id\":\"ve5e\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"van\",\"fuel\":\"electric\",\"value\":300000,\"registeredThisYear\":true}]}") []).map (·.due)) == [0]
-- Bus 12 seats: 25 %; bus 30 seats: 0 %; existing car (not registered this year): []
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((vehicleExcise.run [] (vehExcT "{\"id\":\"ve6\",\"year\":2025,\"household\":{\"id\":\"ve6\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"bus\",\"seats\":12,\"value\":400000,\"registeredThisYear\":true}]}") []).map (·.due)) == [100000]
#guard ((vehicleExcise.run [] (vehExcT "{\"id\":\"ve7\",\"year\":2025,\"household\":{\"id\":\"ve7\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"bus\",\"seats\":30,\"value\":400000,\"registeredThisYear\":true}]}") []).map (·.due)) == [0]
#guard ((vehicleExcise.run [] carbonT0 []).map (·.due)) == []

/-! ### Surtax on imported motor vehicles older than 5 years (Customs and Excise Act Cap. 322 s. 77 (1) (a), (2) & Fourth Schedule Part II (B), 2025 & 2026)

* Customs and Excise (Amendment) Act No. 18 of 2015 ss. 4 & 13 App. III (held `owners/ZM/law/acts/zm_node4885_cea18_2015.pdf`,
  sha256 `5b5ffc4951a998bbe9ff4c371a7430319a5c4115d46e92f5abc12bbb57ccc664`, pp. 429 & 441):
  - s. 77 (1) (a): `"There shall be charged, levied, collected, and paid a surtax at the rates specified in the surtax tariff set out in the Fourth Schedule in respect of— (a) goods which are imported into, manufactured or produced in Zambia"`
  - s. 77 (2): `"Subject to paragraph (a) of subsection (1), a surtax is payable on every motor vehicle older than five years."`
  - Fourth Schedule Part II (B) (App. III p. 441; updated to HS 2022 subheadings and confirmed verbatim in ZRA 2026 Customs Tariff Book
    pp. 540-541, held `owners/ZM/law/zra/Customs-Tariff-Book-2026-schedules.txt`, citing `"Act No. 18 of 2015"`): flat **K2,000** per vehicle (`No.`)
    on headings `8701.21-8701.29` (road tractors for semi-trailers, including electric propulsion `8701.24.00`), `8702` (buses >=10 persons),
    `8703` (motor cars), `8704` (goods vehicles), `8705` (special purpose motor vehicles), and `8711` (motorcycles/mopeds).
  - Unchanged across 2025 and 2026 (no amendment in Acts 11/2025 or 18/2025). Unlike carbon emission surtax under s. 77 (1) (b),
    s. 77 (2) does NOT exempt electric or non-pollutant motor vehicles. -/

def usedVehicleSurtaxStatute : String :=
  "Customs and Excise Act Cap. 322 s. 77 (1) (a), (2) & Fourth Schedule Part II (B) as enacted by Act No. 18 of 2015 ss. 4 & 13 App. III (held owners/ZM/law/acts/zm_node4885_cea18_2015.pdf; confirmed unchanged 2025 & 2026 in ZRA 2026 Customs Tariff Book pp. 540-541): K2,000 flat surtax on every imported motor vehicle older than 5 years (headings 8701.2x, 8702, 8703, 8704, 8705, 8711)"

private def usedVehicleSurtaxKinds : List String :=
  ["", "car", "van", "truck", "bus", "motorcycle", "taxi", "tractor", "special"]

private def usedVehicleRecords (g : CanonGlobal) : List (Lean.Json × String × String) :=
  let fromAssets :=
    ((TaxKernel.K.«assets».arr g.raw).toList.zipIdx.filter fun (j, _) => TaxKernel.K.«kind».str j == "vehicle").map fun (j, i) =>
      (j, s!"asset {i + 1}", TaxKernel.K.«vehicleKind».str j)
  let fromCompany :=
    if g.entity == .company then
      let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
      (TaxKernel.K.«vehicles».arr cj).toList.zipIdx.map fun (j, k) =>
        let vk := TaxKernel.K.«vehicleKind».str j
        (j, s!"company vehicle {k + 1}", if vk == "" then TaxKernel.K.«kind».str j else vk)
    else []
  fromAssets ++ fromCompany

private def usedVehicleAge? (g : CanonGlobal) (j : Lean.Json) : Option Int :=
  let yr : Int := if g.year > 0 then g.year else 2025
  let ay := TaxKernel.K.«ageYears».int j (-1)
  if 0 ≤ ay then some ay
  else
    let my := TaxKernel.K.«manufactureYear».int j 0
    if 0 < my then some (yr - my)
    else
      let fry := TaxKernel.K.«firstRegYear».int j 0
      if 0 < fry then some (yr - fry)
      else none

def usedVehicleSurtaxCharges (g : CanonGlobal) : List Charge :=
  (usedVehicleRecords g).zipIdx.filterMap fun ((j, src, vk), k) =>
    let isImp := TaxKernel.K.«imported».bool j false || TaxKernel.K.«importedThisYear».bool j false
    if !isImp || !(usedVehicleSurtaxKinds.contains vk) then none
    else
      match usedVehicleAge? g j with
      | some age =>
        if 5 < age then
          some (flatCharge .goodsOther
            "Surtax on imported motor vehicles older than 5 years (Fourth Schedule Part II (B))"
            2000 (base := 1) (event := s!"vehicle {k + 1} ({src})") (bearer := .entity)
            (statute := usedVehicleSurtaxStatute))
        else none
      | none => none

def usedVehicleSurtaxNotes (g : CanonGlobal) : List String :=
  (usedVehicleRecords g).zipIdx.filterMap fun ((j, src, vk), k) =>
    let isImp := TaxKernel.K.«imported».bool j false || TaxKernel.K.«importedThisYear».bool j false
    if !isImp || !(usedVehicleSurtaxKinds.contains vk) then none
    else
      match usedVehicleAge? g j with
      | some _ => none
      | none =>
        some s!"5120 Surtax on imported motor vehicles older than 5 years (Fourth Schedule Part II (B)): vehicle {k + 1} ({src}, {if vk == "" then "car" else vk}): ageYears / manufactureYear / firstRegYear not given (grade C)"

def usedVehicleSurtax : Family :=
  { name := "5120 Surtax on imported motor vehicles older than 5 years (Fourth Schedule Part II (B))",
    covers := [],
    run := fun _ g _ => usedVehicleSurtaxCharges g }

-- Fix 73 guards: Fourth Schedule Part II (B) surtax on imported motor vehicles older than 5 years (Act 18/2015 ss. 4 & 13 App. III)
-- Age boundary: age == 5 -> 0 (not older than 5 years); age == 6 -> K2,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((usedVehicleSurtax.run [] (vehExcT "{\"id\":\"uv1\",\"year\":2025,\"household\":{\"id\":\"uv1\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"imported\":true,\"ageYears\":5}]}") []).map (·.due)) == []
#guard ((usedVehicleSurtax.run [] (vehExcT "{\"id\":\"uv2\",\"year\":2025,\"household\":{\"id\":\"uv2\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"imported\":true,\"ageYears\":6}]}") []).map (·.due)) == [2000]
-- Year boundary (2025 vs 2026) on a 2020-manufactured car: age 5 in 2025 (0) -> age 6 in 2026 (K2,000)
#guard ((usedVehicleSurtax.run [] (vehExcT "{\"id\":\"uv3a\",\"year\":2025,\"household\":{\"id\":\"uv3a\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"imported\":true,\"manufactureYear\":2020}]}") []).map (·.due)) == []
#guard ((usedVehicleSurtax.run [] (vehExcT "{\"id\":\"uv3b\",\"year\":2026,\"household\":{\"id\":\"uv3b\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"imported\":true,\"manufactureYear\":2020}]}") []).map (·.due)) == [2000]
-- Electric car >5 yrs (s. 77 (2) has no electric exemption, ZRA 2026 Tariff Book p. 541): K2,000; motorcycle >5 yrs (8711): K2,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((usedVehicleSurtax.run [] (vehExcT "{\"id\":\"uv4\",\"year\":2025,\"household\":{\"id\":\"uv4\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"fuel\":\"electric\",\"importedThisYear\":true,\"firstRegYear\":2018}]}") []).map (·.due)) == [2000]
#guard ((usedVehicleSurtax.run [] (vehExcT "{\"id\":\"uv5\",\"year\":2025,\"household\":{\"id\":\"uv5\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"motorcycle\",\"imported\":true,\"firstRegYear\":2017}]}") []).map (·.due)) == [2000]
-- Company fleet vehicle (tractor 8701.2x) >5 yrs: K2,000; existing non-imported car (carbonT0): []; bicycle: []
#guard ((usedVehicleSurtax.run [] (vehExcT "{\"id\":\"uv6\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":1000000,\"profit\":100000,\"vehicles\":[{\"kind\":\"tractor\",\"imported\":true,\"manufactureYear\":2019}]}}") []).map (·.due)) == [2000]
#guard ((usedVehicleSurtax.run [] carbonT0 []).map (·.due)) == []
#guard ((usedVehicleSurtax.run [] (vehExcT "{\"id\":\"uv7\",\"year\":2025,\"household\":{\"id\":\"uv7\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"bicycle\",\"imported\":true,\"ageYears\":10}]}") []).map (·.due)) == []
/-! ### Export duty (Customs and Excise Act Cap. 322 s. 72A & Ninth Schedule, OECD 5124; 2025 & 2026)

* Primary statutory sources (verified identical across 2025 & 2026; last amended by Act No. 25 of 2022 s. 15 & App. IV;
  no Ninth Schedule amendment in Acts No. 25/2023, No. 24/2024, No. 11/2025, or No. 18/2025):
  - **ZRA 2026 Customs Tariff Book**, Ninth Schedule (Section 72A) Export Tariff, pp. 542-550
    (`https://www.zra.org.zm/wp-content/uploads/2026/08/Customs-Tariff-Book.pdf`, PDF sha256
    `4e625caf4b9ce399cf4b61cfa6d8cc92350648a24ec1801b1e88da2304c71101`; excerpt held
    `owners/ZM/law/zra/Customs-Tariff-Book-2026-schedules.txt`, sha256 `141ec148...`, lines 1604-2033);
  - **Customs and Excise (Amendment) Act No. 18 of 2015** s. 15 & App. IV (`owners/ZM/law/acts/zm_node4885_cea18_2015.pdf`):
    Chapter 44 wood export duty headings (40 % / 20 %);
  - **Customs and Excise (Amendment) Act No. 47 of 2016** s. 14 (`zm_node6198_cea47_2016.pdf`): deletes heading 44.10
    (particle board); note ZRA 2026 Customs Tariff Book pp. 546-547 publishes pure ad valorem 40 % / 20 % on headings
    44.01-44.07 / 44.08-44.13;
  - **Customs and Excise (Amendment) Act No. 19 of 2018** s. 17 (a) (`zm_node7848_cea19_2018.pdf`): raises manganese ores
    `2602.00.00` from 10 % to 15 %;
  - **Customs and Excise (Amendment) Act No. 16 of 2019** ss. 4 & 13, App. IV (`zm_node8270_cea16_2019.pdf`):
    - s. 72A (2): `"Despite subsection (1), where the goods set out in the Ninth Schedule are imported and bonded in the
      Republic, and are re-exported in bond, the export duty applicable on those goods shall not be paid."`
    - Headings `7106-7112` precious metals & waste/scrap: 15 %;
  - **Customs and Excise (Amendment) Act No. 21 of 2020** s. 20 (`zm_node8672_cea21_2020.pdf`): deletes `4103.20.00`
    (raw hides/skins of reptiles);
  - **Customs and Excise (Amendment) Act No. 45 of 2021** s. 10 & App. V (`R4/fetch/zm9/zm_act_9975.txt`): deletes
    `1005.90.00` (maize) and `81.07`, updates `71.12` (excluding heading 85.49), `8106.10/90` bismuth scrap (`**`), and
    `81.12` base-metal scrap (`**`);
  - **Customs and Excise (Amendment) Act No. 25 of 2022** s. 15 & App. IV (`R4/fetch/zm9/zm_act_10829.txt`): splits
    heading `26.08` into zinc ores `2608.00.11/.19` (10 %) and zinc concentrates `2608.00.21/.29` (`free`).
* Mixed duties footnotes (Tariff Book p. 550):
  - `*`: `"25% or KR 80 (eighty kwacha) per tonne whichever is greater"` (`7204.41/.49/.50`);
  - `**`: `"25% or KR 1,000 (one thousand kwacha) per tonne whichever is greater"` (`7204.10/.21/.29/.30`, `74.04`,
    `75.03`, `78.02`, `79.02`, `80.02`, `8101.97`, `Ex8103.30`, `8104.20`, `8105.30`, `8106.10/.90`, `8108.30`, `8109.30`,
    `8110.20`, `Ex8111.00`, `8112.13/.22/Ex31/Ex39/Ex41/Ex49/.52/.61/Ex92`, `81.13`).
* Input records read: `company.sales[]` entries with `"export": true` (or `"exported": true`) and optional top-level
  `"exports"[]` array; fields `"hs"` (HS code), `"net"` (or `"customsValue"` / `"value"`), `"tonnes"` / `"massKg"` /
  `"massG"` (required for mixed `*`/`**` lines; absent -> Grade C note, never guessed), and `"reExportedInBond"` (or
  `"bondedReExport"`: s. 72A (2) exemption). Exported sales without `"hs"` are left untouched. -/

/-- One Ninth Schedule export tariff rate: ad valorem bp, plus optional specific minimum per tonne (ZMW, higher-of). -/
structure ExportRate where
  advBp : Int
  minPerTonne : Int := 0
  statute : String
  deriving Repr, DecidableEq, Inhabited

private def exportStatBase : String :=
  "Customs and Excise Act Cap. 322 s. 72A & Ninth Schedule (ZRA 2026 Customs Tariff Book pp. 542-550, unchanged 2025 & 2026)"

private def expFree : ExportRate :=
  { advBp := 0, minPerTonne := 0,
    statute := s!"{exportStatBase}; Act No. 25 of 2022 s. 15 & App. IV: zinc concentrates 2608.00.21/.29 free (0 %)" }

private def exp10 : ExportRate :=
  { advBp := 1000, minPerTonne := 0,
    statute := s!"{exportStatBase}: 10 % ad valorem (ores/concentrates/slag Ch. 26, raw hides 41.01/41.02/4103.30/.90, pig iron/powders 7201.10/.20/72.05, copper/nickel mattes 74.01/75.01)" }

private def exp15 : ExportRate :=
  { advBp := 1500, minPerTonne := 0,
    statute := s!"{exportStatBase}; Act No. 19 of 2018 s. 17 (a) (2602.00.00) & Act No. 16 of 2019 s. 13 App. IV (71.06-71.12): 15 % ad valorem" }

private def exp20 : ExportRate :=
  { advBp := 2000, minPerTonne := 0,
    statute := s!"{exportStatBase} pp. 546-547 (Act No. 18 of 2015 s. 15 App. IV; Act No. 47 of 2016 s. 14 (c) deleting 44.10): 20 % ad valorem on semi-processed wood (44.08, 44.09, 44.11-44.13)" }

private def exp40 : ExportRate :=
  { advBp := 4000, minPerTonne := 0,
    statute := s!"{exportStatBase} p. 546 (Act No. 18 of 2015 s. 15 App. IV): 40 % ad valorem on raw/sawn wood & charcoal (44.01-44.05, 44.07)" }

private def expScrap80 : ExportRate :=
  { advBp := 2500, minPerTonne := 80,
    statute := s!"{exportStatBase} pp. 548, 550 (*): 25 % or K80 per tonne, whichever is greater (ferrous scrap 7204.41/.49/.50)" }

private def expScrap1000 : ExportRate :=
  { advBp := 2500, minPerTonne := 1000,
    statute := s!"{exportStatBase} pp. 548-550 (**; Act No. 45 of 2021 s. 10 App. V): 25 % or K1,000 per tonne, whichever is greater (metal waste & scrap)" }

/-- Complete Ninth Schedule Export Tariff lookup table (HS prefix -> rate). -/
def exportTariffLines : List (String × ExportRate) :=
  -- 0 % free (Act No. 25 of 2022 s. 15 & App. IV)
  (["26080021", "26080029"].map (·, expFree))
  -- 10 % ad valorem (Ch. 26 uniform headings + 2608 ores + Ch. 41 hides + Ch. 72/74/75)
  ++ (["2601", "2603", "2604", "2605", "2606", "2607", "26080011", "26080019",
       "2609", "2610", "2611", "2612", "2613", "2614", "2615", "2616", "2617",
       "2618", "2619", "2620", "2621",
       "4101", "4102", "410330", "410390",
       "720110", "720120", "7205", "7401", "7501"].map (·, exp10))
  -- 15 % ad valorem (26.02 manganese & 71.01-71.12 precious stones/metals)
  ++ (["2602", "7101", "7102", "7103", "7104", "7105", "7106", "7107", "7108", "7109", "7110", "7111", "7112"].map (·, exp15))
  -- 40 % ad valorem (44.01-44.05, 44.07)
  ++ (["4401", "4402", "4403", "4404", "4405", "4407"].map (·, exp40))
  -- 20 % ad valorem (44.08, 44.09, 44.11-44.13; 44.10 deleted by Act 47/2016)
  ++ (["4408", "4409", "4411", "4412", "4413"].map (·, exp20))
  -- * 25 % or K80/tonne whichever is greater (7204.41/.49/.50)
  ++ (["720441", "720449", "720450"].map (·, expScrap80))
  -- ** 25 % or K1,000/tonne whichever is greater (cast iron/alloy/tinned scrap & non-ferrous/base-metal scrap)
  ++ (["720410", "720421", "720429", "720430",
       "7404", "7503", "7802", "7902", "8002",
       "810197", "810330", "810420", "810530", "810610", "810690",
       "810830", "810930", "811020", "811100",
       "811213", "811222", "811231", "811239", "811241", "811249", "811252", "811261", "811292",
       "8113"].map (·, expScrap1000))

private def exportRecords (g : CanonGlobal) : List (Lean.Json × String) :=
  let fromSales :=
    let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
    (TaxKernel.K.«sales».arr cj).toList.zipIdx.filterMap fun (j, i) =>
      if TaxKernel.K.«export».bool j false || TaxKernel.K.«exported».bool j false then
        some (j, s!"company sale {i + 1}")
      else none
  let fromExports :=
    (TaxKernel.K.«exports».arr g.raw).toList.zipIdx.map fun (j, i) =>
      (j, s!"export {i + 1}")
  fromSales ++ fromExports

private def exportValue (j : Lean.Json) : Int :=
  let n := TaxKernel.K.«net».int j 0
  if 0 < n then n
  else
    let cv := TaxKernel.K.«customsValue».int j 0
    if 0 < cv then cv else pos (TaxKernel.K.«value».int j 0)

/-- Specific duty (ZMW) on a mixed-rate scrap-metal export from `tonnes`, `massKg`, or `massG`; `none` when no mass given. -/
private def exportSpecificDue? (j : Lean.Json) (perTonne : Int) : Option Int :=
  let t := TaxKernel.K.«tonnes».int j 0
  if 0 < t then some (perTonne * t)
  else
    let kg := TaxKernel.K.«massKg».int j 0
    if 0 < kg then some (divR .down (perTonne * kg) 1000)
    else
      let g := TaxKernel.K.«massG».int j 0
      if 0 < g then some (divR .down (perTonne * g) 1000000)
      else none

def exportDutyCharges (g : CanonGlobal) : List Charge :=
  (exportRecords g).filterMap fun (j, src) =>
    if TaxKernel.K.«reExportedInBond».bool j false || TaxKernel.K.«bondedReExport».bool j false then none
    else
      let hsRaw := TaxKernel.K.«hs».str j
      if hsRaw == "" then none
      else
        match hsNormalize hsRaw with
        | none => none
        | some hs =>
          match hsBest exportTariffLines hs with
          | none => none
          | some (matchedPrefix, r) =>
            if r.advBp == 0 && r.minPerTonne == 0 then none
            else
              let val := exportValue j
              if r.minPerTonne == 0 then
                if val ≤ 0 then none
                else
                  let due := divR .down (r.advBp * val) 10000
                  some (flatCharge .goodsOther
                    s!"Export duty (Ninth Schedule, HS {matchedPrefix})" due (base := val)
                    (event := s!"{src} (HS {hs})") (bearer := .entity) (statute := r.statute))
              else
                match exportSpecificDue? j r.minPerTonne with
                | none => none
                | some specDue =>
                  let advDue := divR .down (r.advBp * val) 10000
                  let due := max advDue specDue
                  if due ≤ 0 then none
                  else
                    some (flatCharge .goodsOther
                      s!"Export duty (Ninth Schedule, HS {matchedPrefix})" due (base := val)
                      (event := s!"{src} (HS {hs})") (bearer := .entity) (statute := r.statute))

def exportDutyNotes (g : CanonGlobal) : List String :=
  (exportRecords g).filterMap fun (j, src) =>
    if TaxKernel.K.«reExportedInBond».bool j false || TaxKernel.K.«bondedReExport».bool j false then none
    else
      let hsRaw := TaxKernel.K.«hs».str j
      if hsRaw == "" then none
      else
        match hsNormalize hsRaw with
        | none =>
          some s!"5120 Export duty (Ninth Schedule, s. 72A): {src}: HS '{hsRaw}' is not a valid 2-10 digit HS code (grade C)"
        | some hs =>
          match hsBest exportTariffLines hs with
          | some (matchedPrefix, r) =>
            if 0 < r.minPerTonne then
              match exportSpecificDue? j r.minPerTonne with
              | some _ => none
              | none =>
                some s!"5120 Export duty (Ninth Schedule, s. 72A): {src} (HS {hs}, matched {matchedPrefix}): mass (tonnes / massKg / massG) required for mixed duty (25 % or K{r.minPerTonne}/tonne, whichever is greater) — not computed (grade C)"
            else none
          | none =>
            let finer := exportTariffLines.filter fun (p, _) => hsFiner p hs
            if finer.isEmpty then none
            else
              some s!"5120 Export duty (Ninth Schedule, s. 72A): {src} (HS {hs}): HS code is coarser than Ninth Schedule subheadings with differing rates or scope — not computed (grade C)"

def exportDuty : Family :=
  { name := "5120 Export duty (Customs and Excise Act Ninth Schedule, s. 72A)",
    covers := [],
    run := fun _ g _ => exportDutyCharges g }

-- Fix 75 guards: Ninth Schedule (s. 72A) Export Tariff (2025 & 2026)
-- 1. Copper concentrate 2603.00.21 (10 %): net 1,000,000 -> 100,000; non-exported sale -> []
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex1\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":1000000,\"profit\":100000,\"sales\":[{\"good\":\"other\",\"net\":1000000,\"export\":true,\"hs\":\"2603.00.21\"}]}}") []).map (·.due)) == [100000]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex1b\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":1000000,\"profit\":100000,\"sales\":[{\"good\":\"other\",\"net\":1000000,\"export\":false,\"hs\":\"2603.00.21\"}]}}") []).map (·.due)) == []
-- 2. Zinc ores 2608.00.11 (10 %) vs Zinc concentrates 2608.00.21 (free, Act 25/2022 s. 15 & App. IV) vs coarse "2608" (Grade C)
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex2a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":500000,\"export\":true,\"hs\":\"2608.00.11\"}]}}") []).map (·.due)) == [50000]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex2b\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":500000,\"export\":true,\"hs\":\"2608.00.21\"}]}}") []).map (·.due)) == []
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex2c\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":500000,\"export\":true,\"hs\":\"2608\"}]}}") []).map (·.due)) == []
#guard (exportDutyNotes (vehExcT "{\"id\":\"ex2c\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":500000,\"export\":true,\"hs\":\"2608\"}]}}")).length == 1
-- 3. Manganese ore 2602.00.00 (15 %, Act 19/2018) & Gold 7108.12.00 (15 %, Act 16/2019)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex3a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":200000,\"export\":true,\"hs\":\"2602.00.00\"}]}}") []).map (·.due)) == [30000]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex3b\",\"year\":2026,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":400000,\"export\":true,\"hs\":\"7108.12.00\"}]}}") []).map (·.due)) == [60000]
-- 4. Wood: raw logs 4403.49.00 (40 %), plywood 4412.31.00 (20 %), deleted particle board 4410.11.00 (0 %)
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex4a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":100000,\"export\":true,\"hs\":\"4403.49.00\"}]}}") []).map (·.due)) == [40000]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex4b\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":100000,\"export\":true,\"hs\":\"4412.31.00\"}]}}") []).map (·.due)) == [20000]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex4c\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":100000,\"export\":true,\"hs\":\"4410.11.00\"}]}}") []).map (·.due)) == []
-- 5. Raw hides: bovine 4101.20.00 (10 %), swine 4103.30.00 (10 %), deleted reptile 4103.20.00 (0 %, Act 21/2020 s. 20)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex5a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":50000,\"export\":true,\"hs\":\"4101.20.00\"}]}}") []).map (·.due)) == [5000]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex5b\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":50000,\"export\":true,\"hs\":\"4103.20.00\"}]}}") []).map (·.due)) == []
-- 6. Mixed duty * (7204.41.00: 25 % or K80/tonne): 10t @ K2,000 -> max(500, 800) = 800; 10t @ K10,000 -> max(2500, 800) = 2500
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex6a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":2000,\"export\":true,\"hs\":\"7204.41.00\",\"tonnes\":10}]}}") []).map (·.due)) == [800]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex6b\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":10000,\"export\":true,\"hs\":\"7204.41.00\",\"tonnes\":10}]}}") []).map (·.due)) == [2500]
-- 7. Mixed duty ** (7404.00.00 copper scrap: 25 % or K1,000/tonne): 5,000 kg @ K10,000 -> max(2500, 5000) = 5000; 5t @ K40,000 -> 10000; missing mass -> [] + Grade C note
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex7a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":10000,\"export\":true,\"hs\":\"7404.00.00\",\"massKg\":5000}]}}") []).map (·.due)) == [5000]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex7b\",\"year\":2026,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":40000,\"export\":true,\"hs\":\"7404.00.00\",\"tonnes\":5}]}}") []).map (·.due)) == [10000]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex7c\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":40000,\"export\":true,\"hs\":\"7404.00.00\"}]}}") []).map (·.due)) == []
#guard (exportDutyNotes (vehExcT "{\"id\":\"ex7c\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":40000,\"export\":true,\"hs\":\"7404.00.00\"}]}}")).length == 1
-- 8. s. 72A (2) re-export in bond exemption (Act 16/2019 s. 4) & top-level exports on household & non-Ninth-Schedule HS (coffee 0901.11.00)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex8a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"other\",\"net\":1000000,\"export\":true,\"hs\":\"2603.00.21\",\"reExportedInBond\":true}]}}") []).map (·.due)) == []
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex8b\",\"year\":2025,\"household\":{\"id\":\"ex8b\",\"adults\":[{\"age\":40}]},\"exports\":[{\"hs\":\"7102.31.00\",\"value\":200000}]}") []).map (·.due)) == [30000]
#guard ((exportDuty.run [] (vehExcT "{\"id\":\"ex8c\",\"year\":2025,\"entity\":\"company\",\"company\":{\"sales\":[{\"good\":\"food\",\"net\":1000000,\"export\":true,\"hs\":\"0901.11.00\"}]}}") []).map (·.due)) == []

/-! ### Mobile Money Transaction Levy (4400) — Mobile Money Transaction Levy Act No. 28 of 2023 s. 5 (1) & 2026 Amendment

Sources (held official ZRA copies):
* 2025 rates: Mobile Money Transaction Levy Act No. 28 of 2023 s. 5 (1), printed verbatim in ZRA `2026-Budget-Highlights.pdf`
  (held `owners/ZM/law/zra/2026-Budget-Highlights.pdf`, sha256 `d921802bd4ce207a11b069df742152718f649539b7e137f2eba92bfeb45e2bd1`,
  p. 10 §3.1.1 "Current Mobile Money Levy (K)"):
  Between K1 to K150: K0.16; Above K150 to K300: K0.20; Above K300 to K500: K0.40; Above K500 to K1,000: K1.00;
  Above K1,000 to K3,000: K1.60; Above K3,000 to K5,000: K2.00; Above K5,000 to K10,000: K3.00.
  (Transactions >K10,000 in 2025 are not printed in the held 2026 Budget Highlights table -> Grade C note, not guessed.)
* 2026 rates (in force 1 Jan 2026): Mobile Money Transaction Levy Act No. 28 of 2023 s. 5 (1) as amended for 2026,
  printed verbatim in ZRA 2026 leaflet `Mobile-Money-Transaction-Levy.pdf`
  (held `owners/ZM/law/zra/Mobile-Money-Transaction-Levy.pdf`, sha256 `bbddbc526e32e71e8ea2e4ce40fe7f01bb9df9bef9397b7c76aeb4c0b3e7d9d2`,
  p. 2 §4 "What are the chargeable rates") and corroborated on bands K1–K10,000 by `2026-Budget-Highlights.pdf` p. 10 §3.1.1:
  Between K1 to K150: K0.32; Above K150 to K300: K0.40; Above K300 to K500: K0.80; Above K500 to K1,000: K2.00;
  Above K1,000 to K3,000: K4.00; Above K3,000 to K5,000: K7.50; Above K5,000 to K10,000: K8.00; Above K10,000: K10.00.
* Scope & conditions (ZRA `Mobile-Money-Transaction-Levy.pdf` §§2-3 & `2026-Budget-Highlights.pdf` §3.2.1):
  - Applies per transfer transaction on mobile money platforms (person-to-person transfers, person-to/from-Government,
    utility bills, merchant payments, bank-to-wallet transfers, and in 2026 explicitly same-person wallet transfers per s. 2).
  - Cash withdrawals (`flows.mobileMoneyWithdrawals`) are outside the transfer levy.
  - Minister SI exemption (`exempt: true` on a transaction record) -> 0 levy (modelled as input flag; no SI issued per ZRA §3).
  - Per-transaction inputs: `flows.mobileMoneyTransactions` (or top-level `mobileMoneyTransactions`: numbers or
    `{"amount": ..., "count": ..., "exempt": ...}` objects) or `flows.mobileMoneyTransfers` paired with `flows.mobileMoneyCount == 1`.
  - Annual aggregate `flows.mobileMoneyTransfers` without per-transaction breakdown cannot be priced by a tiered
    per-transaction ngwee schedule -> 0 booked + Grade C `unsupported` note. Absent inputs -> `[]` and no note. -/

def mobileMoneyLevyNgwee (is2026 : Bool) (amt : Int) : Option Int :=
  if amt < 1 then some 0
  else if !is2026 then
    -- Mobile Money Transaction Levy Act No. 28 of 2023 s. 5 (1) (2025 rates, ZRA 2026-Budget-Highlights.pdf p. 10 §3.1.1)
    if amt ≤ 150 then some 16
    else if amt ≤ 300 then some 20
    else if amt ≤ 500 then some 40
    else if amt ≤ 1000 then some 100
    else if amt ≤ 3000 then some 160
    else if amt ≤ 5000 then some 200
    else if amt ≤ 10000 then some 300
    else none
  else
    -- Mobile Money Transaction Levy Act No. 28 of 2023 s. 5 (1) as amended for 2026 (ZRA Mobile-Money-Transaction-Levy.pdf p. 2 §4 & 2026-Budget-Highlights.pdf p. 10 §3.1.1)
    if amt ≤ 150 then some 32
    else if amt ≤ 300 then some 40
    else if amt ≤ 500 then some 80
    else if amt ≤ 1000 then some 200
    else if amt ≤ 3000 then some 400
    else if amt ≤ 5000 then some 750
    else if amt ≤ 10000 then some 800
    else some 1000

private def mobileMoneyTxItems (g : CanonGlobal) : List (Int × Int × Bool) :=
  let flows := g.raw.getObjValD TaxKernel.K.«flows».name
  let arr1 := TaxKernel.K.«mobileMoneyTransactions».arr flows
  let arr := if arr1.isEmpty then TaxKernel.K.«mobileMoneyTransactions».arr g.raw else arr1
  if !arr.isEmpty then
    arr.toList.filterMap fun el =>
      match el.getInt? with
      | .ok v => if v > 0 then some (v, 1, false) else none
      | .error _ =>
        let v := TaxKernel.K.«amount».int el
        let n := let c := TaxKernel.K.«count».int el; if c > 0 then c else 1
        let ex := TaxKernel.K.«exempt».bool el
        if v > 0 then some (v, n, ex) else none
  else
    let agg := TaxKernel.K.«mobileMoneyTransfers».int flows
    let cnt := TaxKernel.K.«mobileMoneyCount».int flows
    if agg > 0 && cnt == 1 then [(agg, 1, false)] else []

private def mobileMoneyAggUnpriced (g : CanonGlobal) : Bool :=
  let flows := g.raw.getObjValD TaxKernel.K.«flows».name
  let arr1 := TaxKernel.K.«mobileMoneyTransactions».arr flows
  let arr2 := TaxKernel.K.«mobileMoneyTransactions».arr g.raw
  let agg := TaxKernel.K.«mobileMoneyTransfers».int flows
  let cnt := TaxKernel.K.«mobileMoneyCount».int flows
  arr1.isEmpty && arr2.isEmpty && agg > 0 && cnt != 1

def mobileMoneyStatute (is2026 : Bool) : String :=
  if !is2026 then
    "Mobile Money Transaction Levy Act No. 28 of 2023 s. 5 (1) (held ZRA 2026-Budget-Highlights.pdf p. 10 §3.1.1): per-transfer levy K0.16 (K1-150), K0.20 (K151-300), K0.40 (K301-500), K1.00 (K501-1,000), K1.60 (K1,001-3,000), K2.00 (K3,001-5,000), K3.00 (K5,001-10,000)"
  else
    "Mobile Money Transaction Levy Act No. 28 of 2023 s. 5 (1) as amended for 2026 (held ZRA Mobile-Money-Transaction-Levy.pdf p. 2 §4 & 2026-Budget-Highlights.pdf p. 10 §3.1.1): per-transfer levy K0.32 (K1-150), K0.40 (K151-300), K0.80 (K301-500), K2.00 (K501-1,000), K4.00 (K1,001-3,000), K7.50 (K3,001-5,000), K8.00 (K5,001-10,000), K10.00 (>K10,000)"

def mobileMoneyCharges (is2026 : Bool) (g : CanonGlobal) : List Charge :=
  let items := mobileMoneyTxItems g
  if items.isEmpty then [] else
  let (totNgwee, totBase, priced) := items.foldl (fun (ng, bs, pr) (amt, cnt, ex) =>
    if ex then (ng, bs, pr) else
    match mobileMoneyLevyNgwee is2026 amt with
    | some n => (ng + n * cnt, bs + amt * cnt, pr + cnt)
    | none => (ng, bs, pr)) (0, 0, 0)
  let due := (totNgwee + 50) / 100
  if priced > 0 && due > 0 then
    [{ oecd := .transactions,
       tax := "Mobile Money Transaction Levy",
       bearer := .consumer,
       base := totBase,
       gross := due,
       relieved := 0,
       due := due,
       statute := mobileMoneyStatute is2026,
       event := "flows" }]
  else []

def mobileMoneyNotes (is2026 : Bool) (g : CanonGlobal) : List String :=
  let aggNote :=
    if mobileMoneyAggUnpriced g then
      ["4400 Mobile Money Transaction Levy (Act No. 28 of 2023 s. 5 (1)): not computed from annual aggregate flows.mobileMoneyTransfers — per-transaction tiered ngwee schedule requires flows.mobileMoneyTransactions or flows.mobileMoneyCount = 1 (grade C)"]
    else []
  let hiNote :=
    if !is2026 && (mobileMoneyTxItems g).any (fun (amt, _, ex) => !ex && amt > 10000) then
      ["4400 Mobile Money Transaction Levy (2025, Act No. 28 of 2023 s. 5 (1)): transaction above K10,000 not priced — 2025 above-K10,000 band not stated in held ZRA 2026-Budget-Highlights.pdf §3.1.1 (grade C)"]
    else []
  aggNote ++ hiNote

def mobileMoneyLevy25 : Family :=
  { name := "4400 Mobile Money Transaction Levy (Act No. 28 of 2023 s. 5 (1))",
    covers := [],
    run := fun _ g _ => mobileMoneyCharges false g }

def mobileMoneyLevy26 : Family :=
  { name := "4400 Mobile Money Transaction Levy (Act No. 28 of 2023 s. 5 (1), 2026 rates)",
    covers := [],
    run := fun _ g _ => mobileMoneyCharges true g }

-- Fix 76 guards: Mobile Money Transaction Levy (2025 & 2026)
-- 1. 2025 tiers: 10 x K100 (160n), 1 x K1,000 (100n), 1 x K8,000 (300n) = 560n -> K6
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((mobileMoneyLevy25.run [] (vehExcT "{\"id\":\"mm25a\",\"year\":2025,\"household\":{\"id\":\"mm25a\",\"adults\":[{\"age\":40}]},\"flows\":{\"mobileMoneyTransactions\":[{\"amount\":100,\"count\":10},1000,8000]}}") []).map (·.due)) == [6]
-- 2. 2025 single transfer via flows.mobileMoneyTransfers + mobileMoneyCount = 1: K4,000 -> K2.00 = 2
#guard ((mobileMoneyLevy25.run [] (vehExcT "{\"id\":\"mm25b\",\"year\":2025,\"household\":{\"id\":\"mm25b\",\"adults\":[{\"age\":40}]},\"flows\":{\"mobileMoneyTransfers\":4000,\"mobileMoneyCount\":1}}") []).map (·.due)) == [2]
-- 3. 2025 >K10,000 transaction: not guessed ([] + Grade C note)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((mobileMoneyLevy25.run [] (vehExcT "{\"id\":\"mm25c\",\"year\":2025,\"household\":{\"id\":\"mm25c\",\"adults\":[{\"age\":40}]},\"flows\":{\"mobileMoneyTransactions\":[15000]}}") []).map (·.due)) == []
#guard (mobileMoneyNotes false (vehExcT "{\"id\":\"mm25c\",\"year\":2025,\"household\":{\"id\":\"mm25c\",\"adults\":[{\"age\":40}]},\"flows\":{\"mobileMoneyTransactions\":[15000]}}")).length == 1
-- 4. 2026 tiers: 10 x K100 (320n), 1 x K1,000 (200n), 1 x K4,000 (750n), 1 x K8,000 (800n), 1 x K15,000 (1000n) = 3070n -> K31
#guard ((mobileMoneyLevy26.run [] (vehExcT "{\"id\":\"mm26a\",\"year\":2026,\"household\":{\"id\":\"mm26a\",\"adults\":[{\"age\":40}]},\"flows\":{\"mobileMoneyTransactions\":[{\"amount\":100,\"count\":10},1000,4000,8000,15000]}}") []).map (·.due)) == [31]
-- 5. 2026 single transfer >K10,000 via mobileMoneyTransfers + mobileMoneyCount = 1: K25,000 -> K10
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((mobileMoneyLevy26.run [] (vehExcT "{\"id\":\"mm26b\",\"year\":2026,\"household\":{\"id\":\"mm26b\",\"adults\":[{\"age\":40}]},\"flows\":{\"mobileMoneyTransfers\":25000,\"mobileMoneyCount\":1}}") []).map (·.due)) == [10]
-- 6. Exempt transaction (`exempt: true`) -> []; annual aggregate without count/tx list -> [] + Grade C note; absent flows -> [] & 0 notes
#guard ((mobileMoneyLevy26.run [] (vehExcT "{\"id\":\"mm26c\",\"year\":2026,\"household\":{\"id\":\"mm26c\",\"adults\":[{\"age\":40}]},\"flows\":{\"mobileMoneyTransactions\":[{\"amount\":15000,\"exempt\":true}]}}") []).map (·.due)) == []
#guard ((mobileMoneyLevy26.run [] (vehExcT "{\"id\":\"mm26d\",\"year\":2026,\"household\":{\"id\":\"mm26d\",\"adults\":[{\"age\":40}]},\"flows\":{\"mobileMoneyTransfers\":50000}}") []).map (·.due)) == []
#guard (mobileMoneyNotes true (vehExcT "{\"id\":\"mm26d\",\"year\":2026,\"household\":{\"id\":\"mm26d\",\"adults\":[{\"age\":40}]},\"flows\":{\"mobileMoneyTransfers\":50000}}")).length == 1
#guard ((mobileMoneyLevy26.run [] (vehExcT "{\"id\":\"mm26e\",\"year\":2026,\"household\":{\"id\":\"mm26e\",\"adults\":[{\"age\":40}]}}") []).map (·.due)) == []
#guard (mobileMoneyNotes true (vehExcT "{\"id\":\"mm26e\",\"year\":2026,\"household\":{\"id\":\"mm26e\",\"adults\":[{\"age\":40}]}}")).length == 0

/-! ### Mineral Royalty Tax (5120) — Minerals Regulation Commission Act No. 14 of 2024 Part VII s. 68 (1)-(7)

Sources (held official Parliament of Zambia PDFs via an archived copy):
* **Minerals Regulation Commission Act, No. 14 of 2024** (assent 20 Dec 2024, published 26 Dec 2024; repealing and
  replacing Mines and Minerals Development Act, No. 11 of 2015), Part VII ss. 67-73 (held
  `owners/ZM/law/acts/zm_mrc_act14_2024.pdf`, sha256 `5093f9c5b361a768e54d09124460e8d8f0f78a51d0e9cda12df318b944f72eae`):
  - s. 68 (1) (a): `"five percent of the norm value of the base metals produced or recoverable under the licence, except when the base metal is copper, cobalt or vanadium;"`
  - s. 68 (1) (b): `"five percent of the gross value of the energy and industrial minerals produced or recoverable under the licence;"`
  - s. 68 (1) (c): `"six percent of the gross value of the gemstones produced or recoverable under the licence;"`
  - s. 68 (1) (d): `"six percent of the norm value of precious metals produced or recoverable under the licence."`
  - s. 68 (2): `"Where the base metal produced or recoverable under the licence is copper, the mineral royalty payable shall be applied at an incremental value in each price range at the rate of—"`
    `(a)` 4 % when norm price `< US$4,000/tonne`; `(b)` 6.5 % when `US$4,000 <= P < US$5,000/tonne`;
    `(c)` 8.5 % when `US$5,000 <= P < US$7,000/tonne`; `(d)` 10 % when `P >= US$7,000/tonne`.
  - s. 68 (3): `"Where the base metal produced or recoverable under the licence is cobalt or vanadium, the mineral royalty payable is at the rate of eight percent of the norm value of the cobalt or vanadium produced or recoverable."`
  - s. 68 (5): `"A person that is in possession of minerals extracted in the Republic for which mineral royalty has not been paid is liable to pay mineral royalty at the rates set out in subsections (1), (2) and (3)."`
  - s. 72 (1)-(2): Ministerial remission (`remitted: true`) and assay/analysis sample exemption (`assaySample: true`).
* Continuity across 2025 & 2026: identical rates were enacted in Mines and Minerals Development Act No. 11 of 2015 s. 89
  as amended by Act No. 18 of 2018 s. 2 (`zm_mines_act18_2018.pdf`, sha256 `30f776ee...`) and Act No. 29 of 2022 s. 2
  (`zm_mines_act29_2022.pdf`, sha256 `a2bdc30d...`, in operation 1 Jan 2023). Confirmed unchanged for 2026 in ZRA
  `2026-Budget-Highlights.pdf` (no royalty rate change) and Minerals Regulation Commission (Amendment) Act No. 40 of 2026
  (`zm_mrc_act40_2026.pdf`, sha256 `bd12d524...`, amends Board composition ss. 2, 7 & Schedule para 3 (4) only).
* Input records read: `company.minerals[]` / `company.mineralProduction[]` / `company.mineralSales[]` and top-level
  `minerals[]` / `mineralSales[]`. Absent -> `[]` and 0 notes. USD-denominated valuation uses `fxFor g "USD" none`
  (missing exchange rate or missing copper `normPriceUsd` -> Grade C note, never guessed). -/

inductive MineralClass where
  | copper
  | cobaltVanadium
  | baseOther
  | energyIndustrial
  | gemstone
  | precious
  deriving Repr, DecidableEq

private def classifyMineral (s : String) : Option MineralClass :=
  match (String.ofList (s.toList.filter (!Char.isWhitespace ·))).toLower with
  | "copper" | "cu" => some .copper
  | "cobalt" | "co" | "vanadium" | "v" => some .cobaltVanadium
  | "base" | "basemetal" | "basemetals" | "base_metal" | "base_metals"
  | "iron" | "nickel" | "aluminum" | "aluminium" | "lead" | "zinc" | "tin"
  | "magnesium" | "manganese" | "lithium" | "titanium" | "scandium"
  | "molybdenum" | "chromium" | "tungsten" | "tantalum" | "bismuth"
  | "cadmium" | "zirconium" | "antimony" | "beryllium" | "germanium" | "rareearth" => some .baseOther
  | "energy" | "energymineral" | "energyminerals" | "energy_mineral" | "energy_minerals"
  | "coal" | "uranium"
  | "industrial" | "industrialmineral" | "industrialminerals" | "industrial_mineral" | "industrial_minerals"
  | "limestone" | "sand" | "clay" | "gravel" | "gypsum" | "dolomite"
  | "salt" | "phosphate" | "graphite" | "talc" | "barites" | "feldspar" | "fluorspar" | "mica" | "potash" => some .energyIndustrial
  | "gemstone" | "gemstones" | "emerald" | "amethyst" | "diamond" | "aquamarine"
  | "beryl" | "corundum" | "garnet" | "ruby" | "sapphire" | "topaz" | "tourmaline" | "sugilite" => some .gemstone
  | "precious" | "preciousmetal" | "preciousmetals" | "precious_metal" | "precious_metals"
  | "gold" | "silver" | "platinum" | "palladium" | "indium" | "osmium"
  | "rhodium" | "iridium" | "ruthenium" | "selenium" => some .precious
  | _ => none

/-- Incremental copper mineral royalty numerator (in bp * USD per tonne) under Act No. 14 of 2024 s. 68 (2) (a)-(d):
    4 % (< US$4,000), 6.5 % (US$4,000-<5,000), 8.5 % (US$5,000-<7,000), 10 % (>= US$7,000). -/
def copperRoyaltyBpNum (priceUsd : Int) : Int :=
  if priceUsd ≤ 0 then 0 else
  let b1 := min priceUsd 4000
  let b2 := max 0 (min priceUsd 5000 - 4000)
  let b3 := max 0 (min priceUsd 7000 - 5000)
  let b4 := max 0 (priceUsd - 7000)
  400 * b1 + 650 * b2 + 850 * b3 + 1000 * b4

private def mineralRecords (g : CanonGlobal) : List (Lean.Json × String) :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  let collect (obj : Lean.Json) (key : String) (pfx : String) : List (Lean.Json × String) :=
    (arrField obj key).toList.zipIdx.map fun (j, i) => (j, s!"{pfx} {i + 1}")
  collect cj "minerals" "company mineral"
  ++ collect cj "mineralProduction" "company mineralProduction"
  ++ collect cj "mineralSales" "company mineralSale"
  ++ collect g.raw "minerals" "mineral"
  ++ collect g.raw "mineralSales" "mineralSale"

private def mineralKindStr (j : Lean.Json) : String :=
  let m := TaxKernel.K.«mineral».str j
  if m != "" then m else
  let c := TaxKernel.K.«category».str j
  if c != "" then c else TaxKernel.K.«kind».str j

private def mineralExempt (j : Lean.Json) : Bool :=
  TaxKernel.K.«remitted».bool j false
  || TaxKernel.K.«assaySample».bool j false
  || TaxKernel.K.«royaltyPaid».bool j false
  || TaxKernel.K.«exempt».bool j false

private def mineralZmwBase (cls : MineralClass) (j : Lean.Json) : Int :=
  match cls with
  | .energyIndustrial | .gemstone =>
    let gv := TaxKernel.K.«grossValue».int j 0
    if 0 < gv then gv else pos (TaxKernel.K.«value».int j 0)
  | _ =>
    let nv := TaxKernel.K.«normValue».int j 0
    if 0 < nv then nv else pos (TaxKernel.K.«value».int j 0)

private def mineralStatute (cls : MineralClass) (fxNote : String := "") : String :=
  let sfx := if fxNote == "" then "" else s!"; {fxNote}"
  match cls with
  | .copper =>
    s!"Minerals Regulation Commission Act No. 14 of 2024 s. 68 (2) (continuing Act No. 11 of 2015 s. 89 (2) as substituted by Act No. 29 of 2022 s. 2): copper incremental bands 4 % (<US$4,000/t), 6.5 % (US$4,000-<5,000/t), 8.5 % (US$5,000-<7,000/t), 10 % (>=US$7,000/t) on norm value{sfx}"
  | .cobaltVanadium =>
    s!"Minerals Regulation Commission Act No. 14 of 2024 s. 68 (3) (continuing Act No. 11 of 2015 s. 89 (3), Act No. 18 of 2018 s. 2): cobalt & vanadium 8 % of norm value{sfx}"
  | .baseOther =>
    s!"Minerals Regulation Commission Act No. 14 of 2024 s. 68 (1) (a): base metals (other than copper, cobalt, vanadium) 5 % of norm value{sfx}"
  | .energyIndustrial =>
    s!"Minerals Regulation Commission Act No. 14 of 2024 s. 68 (1) (b): energy & industrial minerals 5 % of gross value{sfx}"
  | .gemstone =>
    s!"Minerals Regulation Commission Act No. 14 of 2024 s. 68 (1) (c): gemstones 6 % of gross value{sfx}"
  | .precious =>
    s!"Minerals Regulation Commission Act No. 14 of 2024 s. 68 (1) (d): precious metals 6 % of norm value{sfx}"

def mineralRateBp : MineralClass → Int
  | .cobaltVanadium => 800
  | .baseOther => 500
  | .energyIndustrial => 500
  | .gemstone => 600
  | .precious => 600
  | .copper => 0

private def mineralTaxLabel : MineralClass → String
  | .copper => "Mineral royalty (copper, incremental norm value)"
  | .cobaltVanadium => "Mineral royalty (cobalt/vanadium, 8 % norm value)"
  | .baseOther => "Mineral royalty (base metals, 5 % norm value)"
  | .energyIndustrial => "Mineral royalty (energy/industrial minerals, 5 % gross value)"
  | .gemstone => "Mineral royalty (gemstones, 6 % gross value)"
  | .precious => "Mineral royalty (precious metals, 6 % norm value)"

private def evalMineralRecord (g : CanonGlobal) (j : Lean.Json) (src : String) : Option Charge × Option String :=
  if mineralExempt j then (none, none) else
  let kindStr := mineralKindStr j
  match classifyMineral kindStr with
  | none =>
    (none, some s!"5120 Mineral royalty (Act No. 14 of 2024 s. 68): {src}: unknown or missing mineral category '{kindStr}' (grade C)")
  | some .copper =>
    let nvZmw := mineralZmwBase .copper j
    let pUsdIn := TaxKernel.K.«normPriceUsd».int j 0
    let tonnes := TaxKernel.K.«tonnes».int j 0
    let fx? := fxFor g TaxKernel.Global.Iso4217.USD none
    if 0 < nvZmw && 0 < pUsdIn then
      let due := divR .halfUp (nvZmw * copperRoyaltyBpNum pUsdIn) (10000 * pUsdIn)
      (if 0 < due then some (flatCharge .goodsOther (mineralTaxLabel .copper) due (base := nvZmw)
        (event := s!"{src} (copper @ US${pUsdIn}/t)") (bearer := .entity) (statute := mineralStatute .copper)) else none, none)
    else if 0 < tonnes && 0 < pUsdIn then
      match fx? with
      | some fx =>
        let baseZmw := fx.convert (tonnes * pUsdIn)
        let due := divR .halfUp (tonnes * copperRoyaltyBpNum pUsdIn * fx.num) (10000 * fx.den)
        (if 0 < due then some (flatCharge .goodsOther (mineralTaxLabel .copper) due (base := baseZmw)
          (event := s!"{src} (copper {tonnes}t @ US${pUsdIn}/t)") (bearer := .entity) (statute := mineralStatute .copper fx.note)) else none, none)
      | none =>
        (none, some s!"5120 Mineral royalty (Act No. 14 of 2024 s. 68 (2)): {src}: copper priced in USD requires fxRates.USD to convert norm value to ZMW (grade C)")
    else if 0 < nvZmw && 0 < tonnes then
      match fx? with
      | some fx =>
        let pUsd := divR .down (nvZmw * fx.den) (tonnes * fx.num)
        if 0 < pUsd then
          let due := divR .halfUp (nvZmw * copperRoyaltyBpNum pUsd) (10000 * pUsd)
          (if 0 < due then some (flatCharge .goodsOther (mineralTaxLabel .copper) due (base := nvZmw)
            (event := s!"{src} (copper {tonnes}t, derived US${pUsd}/t)") (bearer := .entity) (statute := mineralStatute .copper fx.note)) else none, none)
        else
          (none, some s!"5120 Mineral royalty (Act No. 14 of 2024 s. 68 (2)): {src}: copper normPriceUsd could not be derived (grade C)")
      | none =>
        (none, some s!"5120 Mineral royalty (Act No. 14 of 2024 s. 68 (2)): {src}: copper requires normPriceUsd (or tonnes + fxRates.USD) for incremental USD/tonne tiers (grade C)")
    else
      (none, some s!"5120 Mineral royalty (Act No. 14 of 2024 s. 68 (2)): {src}: copper requires normPriceUsd and normValue (or tonnes + fxRates.USD) for incremental USD/tonne tiers (grade C)")
  | some cls =>
    let baseZmw := mineralZmwBase cls j
    let bp := mineralRateBp cls
    if 0 < baseZmw then
      let due := divR .halfUp (baseZmw * bp) 10000
      (if 0 < due then some (flatCharge .goodsOther (mineralTaxLabel cls) due (base := baseZmw)
        (event := s!"{src} ({kindStr})") (bearer := .entity) (statute := mineralStatute cls)) else none, none)
    else
      let vUsd :=
        let vu := TaxKernel.K.«valueUsd».int j 0
        if 0 < vu then vu else pos (TaxKernel.K.«tonnes».int j 0 * TaxKernel.K.«normPriceUsd».int j 0)
      if 0 < vUsd then
        match fxFor g TaxKernel.Global.Iso4217.USD none with
        | some fx =>
          let bz := fx.convert vUsd
          let due := divR .halfUp (vUsd * bp * fx.num) (10000 * fx.den)
          (if 0 < due then some (flatCharge .goodsOther (mineralTaxLabel cls) due (base := bz)
            (event := s!"{src} ({kindStr}, US${vUsd})") (bearer := .entity) (statute := mineralStatute cls fx.note)) else none, none)
        | none =>
          (none, some s!"5120 Mineral royalty (Act No. 14 of 2024 s. 68): {src} ({kindStr}): USD value requires fxRates.USD to convert to ZMW (grade C)")
      else (none, none)

def mineralRoyaltyCharges (g : CanonGlobal) : List Charge :=
  (mineralRecords g).filterMap fun (j, src) => (evalMineralRecord g j src).1

def mineralRoyaltyNotes (g : CanonGlobal) : List String :=
  (mineralRecords g).filterMap fun (j, src) => (evalMineralRecord g j src).2

def mineralRoyalty : Family :=
  { name := "5120 Mineral royalty (Minerals Regulation Commission Act No. 14 of 2024 s. 68)",
    covers := [],
    run := fun _ g _ => mineralRoyaltyCharges g }

-- Fix 77 guards: Mineral Royalty Tax (Act No. 14 of 2024 Part VII s. 68, 2025 & 2026)
-- 1. Copper incremental schedule (s. 68 (2)):
--    P=$3,500 -> 4% (K10,000,000 -> K400,000); P=$5,000 -> 4.5% (K10,000,000 -> K450,000);
--    P=$9,000 -> $595/$9,000 (K22,500,000 -> K1,487,500); USD+tonnes+fxRates.USD=25 -> identical K1,487,500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr1a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"copper\",\"normValue\":10000000,\"normPriceUsd\":3500}]}}") []).map (·.due)) == [400000]
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr1b\",\"year\":2025,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"copper\",\"normValue\":10000000,\"normPriceUsd\":5000}]}}") []).map (·.due)) == [450000]
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr1c\",\"year\":2026,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"copper\",\"normValue\":22500000,\"normPriceUsd\":9000}]}}") []).map (·.due)) == [1487500]
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr1d\",\"year\":2025,\"entity\":\"company\",\"fxRates\":{\"USD\":25},\"company\":{\"minerals\":[{\"mineral\":\"copper\",\"tonnes\":100,\"normPriceUsd\":9000}]}}") []).map (·.due)) == [1487500]
-- 2. Cobalt & vanadium 8 % norm value (s. 68 (3)); other base metals (zinc) 5 % norm value (s. 68 (1) (a))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr2a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"cobalt\",\"normValue\":5000000},{\"mineral\":\"vanadium\",\"normValue\":2000000}]}}") []).map (·.due)) == [400000, 160000]
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr2b\",\"year\":2025,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"zinc\",\"normValue\":4000000}]}}") []).map (·.due)) == [200000]
-- 3. Energy & industrial minerals 5 % gross value (s. 68 (1) (b)); gemstones 6 % gross value (s. 68 (1) (c)); precious metals (gold) 6 % norm value (s. 68 (1) (d))
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr3a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"coal\",\"grossValue\":3000000},{\"mineral\":\"limestone\",\"grossValue\":1000000}]}}") []).map (·.due)) == [150000, 50000]
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr3b\",\"year\":2026,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"emerald\",\"grossValue\":2500000},{\"mineral\":\"gold\",\"normValue\":6000000}]}}") []).map (·.due)) == [150000, 360000]
-- 4. Exemptions (s. 72 (1) remitted, s. 72 (2) assaySample, s. 68 (5) royaltyPaid) -> []; missing copper price / FX -> [] + Grade C note; absent -> [] & 0 notes
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr4a\",\"year\":2025,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"gold\",\"normValue\":1000000,\"remitted\":true},{\"mineral\":\"copper\",\"normValue\":1000000,\"normPriceUsd\":9000,\"assaySample\":true},{\"mineral\":\"cobalt\",\"normValue\":1000000,\"royaltyPaid\":true}]}}") []).map (·.due)) == []
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr4b\",\"year\":2025,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"copper\",\"normValue\":10000000}]}}") []).map (·.due)) == []
#guard (mineralRoyaltyNotes (vehExcT "{\"id\":\"mr4b\",\"year\":2025,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"copper\",\"normValue\":10000000}]}}")).length == 1
#guard (mineralRoyaltyNotes (vehExcT "{\"id\":\"mr4c\",\"year\":2025,\"entity\":\"company\",\"company\":{\"minerals\":[{\"mineral\":\"copper\",\"tonnes\":100,\"normPriceUsd\":9000}]}}")).length == 1
#guard ((mineralRoyalty.run [] (vehExcT "{\"id\":\"mr4d\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":1000000,\"profit\":200000}}") []).map (·.due)) == []
#guard (mineralRoyaltyNotes (vehExcT "{\"id\":\"mr4d\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":1000000,\"profit\":200000}}")).length == 0

def otherNotesBase (g : CanonGlobal) : List String :=
  vehicleTaxUnknown "Motor vehicle licence tax ('road tax': private motor cars by net weight, motor-cycles; in fee units)" roadTaxTaxes g
  ++ vehicleTaxUnknown "Carbon emission surtax on motor vehicles (annual, by engine capacity)" carbonTaxes g
  ++ vehicleTaxUnknown "Excise duty on motor vehicles (Second Schedule heading 14)" vehicleExciseTaxes25 g
  ++ usedVehicleSurtaxNotes g
  ++ exportDutyNotes g
  ++ mineralRoyaltyNotes g

def otherNotes (g : CanonGlobal) : List String :=
  otherNotesBase g ++ mobileMoneyNotes false g

def otherNotes26 (g : CanonGlobal) : List String :=
  otherNotesBase g ++ mobileMoneyNotes true g

end ZmGlobal
