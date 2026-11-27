import R4Common
import TaxKernel.Global2

/-! # ZM 2025 & 2026: Other (P3-P7; updated by ownzm for Road Traffic (Amendment) Act No. 49 of 2021)

Motor vehicle licence tax ('road tax': motor vehicles by manufacturer's gross weight, motor-cycles; in fee units):
* Road Traffic Act, 2002 (Act No. 11 of 2002) s. 42 (1) and Second Schedule as repealed and replaced by Road Traffic
  (Amendment) Act No. 49 of 2021 s. 2 (assent 29 Dec 2021, in operation 1 Jan 2022; official Parliament of Zambia PDF
  sha256
  `3a0cd37ab7d7cecd0021109f8ae7a8896b57ec846f2c9238f0c178aeb18110fb`):
  - Item 3: `"For every motor-cycle ... 183.70"` fee units;
  - Item 4: `"For every motor vehicle, if the manufacturer's gross weight—"`
    `(a) does not exceed 800kg 1,100.00; (b) >800-1000kg 1,283.37; (c) >1000-1200kg 1,466.63; (d) >1200-1400kg 1,650.00;`
    `(e) >1400-1600kg 1,833.37; (f) >1600-2000kg 2,016.63; (g) >2000-4000kg 2,292.63; (h) >4000-6000kg 2,566.63;`
    `(i) >6000-9000kg 2,933.37; (j) >9000-12000kg 3,300.00; (k) >12000-15000kg 3,666.63; (l) >15000-17000kg 4,583.37;`
    `(m) >17000-20000kg 5,958.37; (n) exceeds 20000kg 13,750.00` fee units.
* Road Traffic (Amendment) Act No. 8 of 2022 (assent 9 Aug 2022,
  sha256 `022701e9542a4cdd83629dc90e8d66b0aa233e535b7471e2cd0f48bcd2e6bda3`): amends s. 42 only by repealing subsections (3)-(4);
  Second Schedule untouched. No 2023-2026 Road Traffic amendment Act on Parliament of Zambia Acts index or ZambiaLII (checked 2026-11-27).
* Fee unit K0.40 ("forty ngwee") from 19 April 2024: Fees and Fines (Fee and Penalty Unit Value) (Amendment) Regulations, 2024
  (SI 25 of 2024); no later fee-unit SI on ZambiaLII (checked 2026-11-27).
* Kwacha amounts = `floor(fee_units * 0.40)` (same whole-Kwacha rounding down as carbon surtax):
  motorcycle 73 (73.48); motor vehicles 440 / 513 / 586 / 660 / 733 / 806 / 917 / 1026 / 1173 / 1320 / 1466 / 1833 / 2383 / 5500.
  Government/farm/dealer licences and half-yearly (55 %) / quarterly (30 %) licences not separately modelled. -/

namespace ZmGlobal
open TaxKernel TaxKernel.Global


def roadTaxTaxes : List VehicleTax :=
  [ { name := "Motor vehicle licence tax (motor vehicle, by manufacturer's gross weight)",
      kinds := ["car", "van", "truck", "bus"],
      parts := [(.massKg, QtyTable.ofCeilings
        [(800, 440), (1000, 513), (1200, 586), (1400, 660), (1600, 733), (2000, 806),
         (4000, 917), (6000, 1026), (9000, 1173), (12000, 1320), (15000, 1466),
         (17000, 1833), (20000, 2383)] 5500)],
      proRata := false,
      statute := "Road Traffic Act 2002 s. 42 & Second Schedule item 4 as substituted by Act No. 49 of 2021 s. 2 (unchanged by Act 8/2022 & 2023-2026 Acts): 1,100 to 13,750 fee units by manufacturer's gross weight (14 bands), fee unit K0.40 (SI 25 of 2024)" },
    { name := "Motor vehicle licence tax (motor-cycle)",
      kinds := ["motorcycle"],
      fixed := 73,
      proRata := false,
      statute := "Road Traffic Act 2002 s. 42 & Second Schedule item 3 as substituted by Act No. 49 of 2021 s. 2: 183.70 fee units x K0.40 (SI 25 of 2024) = K73.48 (rounded down to K73)" } ]

def roadTax : Family :=
  vehicleTaxFamily "Motor vehicle licence tax ('road tax': private motor cars by net weight, motor-cycles; in fee units)" roadTaxTaxes

def roadTaxT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t0\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t0\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"massKg\": 1100, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((roadTax.run [] roadTaxT0 []).map (·.due)) == [586]
def roadTaxT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 400000, \"massKg\": 1700, \"fuel\": \"diesel\", \"firstRegYear\": 2021}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((roadTax.run [] roadTaxT1 []).map (·.due)) == [806]
def roadTaxT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t2\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t2\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"motorcycle\", \"value\": 30000, \"fuel\": \"petrol\", \"firstRegYear\": 2022}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((roadTax.run [] roadTaxT2 []).map (·.due)) == [73]
def roadTaxT4 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t4\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t4\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"truck\", \"value\": 900000, \"massKg\": 25000, \"fuel\": \"diesel\", \"firstRegYear\": 2022}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((roadTax.run [] roadTaxT4 []).map (·.due)) == [5500]
def roadTaxT3 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t3\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t3\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((roadTax.run [] roadTaxT3 []).map (·.due)) == []

/-! ## Carbon emission surtax (5200; upgraded by ownzm, 2025 & 2026)
Customs and Excise Act (Cap. 322) s. 77 & Fourth Schedule Part II (A) ("Surtax Tariff on Motor Vehicle Emissions"):
* Act No. 18 of 2015 s. 4, Act No. 47 of 2016 s. 5 (`zm_node6198`),
  Act No. 19 of 2018 s. 6 (`zm_node7848`), Act No. 16 of 2019 s. 11 (`zm_node8270`), Act No. 21 of 2020 ss. 4 & 19 (b)
  (`zm_node8672`), Act No. 45 of 2021 s. 3, and Act No. 25 of 2022 s. 13 & Appendix III
  (lines 353-371):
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
      kinds := ["car", "van", "truck", "bus"],
      fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other],
      parts := [(.engineCcm, QtyTable.ofCeilings [(1500, 246), (2000, 492), (3000, 704)] 968)],
      proRata := false,
      statute := "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part II (A) (Act No. 25 of 2022 s. 13 & App. III; unchanged by Acts 25/2023, 24/2024, 11/2025, 18/2025; ZRA 2026 Customs Tariff Book p. 540): 616 / 1232 / 1760 / 2420 fee units by engine capacity, fee unit K0.40 (SI 25 of 2024)" },
    { name := "Carbon emission surtax on motorcycles",
      kinds := ["motorcycle"],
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
#guard ((carbon.run [] carbonT0 []).map (·.due)) == [246]
def carbonT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"engineCcm\": 1501, \"fuel\": \"diesel\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((carbon.run [] carbonT1 []).map (·.due)) == [492]
def carbonT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c2\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c2\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"engineCcm\": 2000, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((carbon.run [] carbonT2 []).map (·.due)) == [492]
def carbonT3 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c3\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c3\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"truck\", \"value\": 150000, \"engineCcm\": 2001, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((carbon.run [] carbonT3 []).map (·.due)) == [704]
def carbonT4 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c4\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c4\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"bus\", \"value\": 150000, \"engineCcm\": 3000, \"fuel\": \"diesel\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((carbon.run [] carbonT4 []).map (·.due)) == [704]
def carbonT5 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c5\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c5\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"engineCcm\": 3001, \"fuel\": \"diesel\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((carbon.run [] carbonT5 []).map (·.due)) == [968]
def carbonT6 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c6\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c6\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"engineCcm\": 1800, \"fuel\": \"electric\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((carbon.run [] carbonT6 []).map (·.due)) == []
def carbonT7 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c7\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c7\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"motorcycle\", \"value\": 150000, \"engineCcm\": 125, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((carbon.run [] carbonT7 []).map (·.due)) == [246]
def carbonT7e : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c7e\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c7e\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"motorcycle\", \"value\": 150000, \"engineCcm\": 125, \"fuel\": \"electric\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((carbon.run [] carbonT7e []).map (·.due)) == []
def carbonT8 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c8\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"c8\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((carbon.run [] carbonT8 []).map (·.due)) == []
#guard (vehicleTaxUnknown "Carbon emission surtax on motor vehicles (annual, by engine capacity)" carbonTaxes carbonT8).length == 1
#guard (vehicleTaxUnknown "Carbon emission surtax on motor vehicles (annual, by engine capacity)" carbonTaxes carbonT6).length == 0

def otherNotes (g : CanonGlobal) : List String :=
  vehicleTaxUnknown "Motor vehicle licence tax ('road tax': private motor cars by net weight, motor-cycles; in fee units)" roadTaxTaxes g
  ++ vehicleTaxUnknown "Carbon emission surtax on motor vehicles (annual, by engine capacity)" carbonTaxes g

end ZmGlobal
