import R4Common
import TaxKernel.Global2

/-! # ZM 2025: Other (P3-P7; generated from specs/pkgs/zm.json)

Motor vehicle licence tax ('road tax': private motor cars by net weight, motor-cycles; in fee units) (Road Traffic Act, 2002 (No. 11 of 2002) s. 42 (1)-(2) and Second Schedule 'Taxes payable on annual licences' items 3 and 6 (commons.laws.africa publication PDF via copy of 2024-08-02, Schedule pp. 251-252 re-read at 400 dpi psm 6); fee unit 40 ngwee from 19 April 2024: Fees and Fines (Fee and Penalty Unit Value) (Amendment) Regulations, 2024 (SI 25 of 2024) reg. 2 amending SI 8 of 2014 reg. 2. The Road Traffic (Fees) Regulations, 2021 (SI 112 of 2021) prescribe registration and document fees only. B: the Road Traffic (Amendment) Acts 2006, 2008 and No. 49 of 2021 were not read (no copy reached), so an amendment of the Second Schedule is not excluded (flag) [text version: Act No. 11 of 2002 as published (commons.laws.africa PDF, copy of 2024-08-02); later amending Acts not read (flag)]): s. 42 (1): 'the taxes specified in the Second Schedule shall be payable in respect of vehicle, motor vehicle and trailer licences'; (2): annual licence = the Schedule tax, half-yearly 55 %, quarterly 30 %. Second Schedule item 6 'For every private motor car, if the net weight- (a) does not exceed 800kg 200; (b) exceeds 800kg but does not exceed 1000kg 250; (c) ... 1200kg 300; (d) ... 1400kg 350; (e) ... 1600kg 400; (f) exceeds 1600kg 500' fee units; item 3 motor-cycle 50. SI 25 of 2024: fee unit 'forty ngwee' (was thirty, SI 41 of 2015; twenty, SI 8 of 2014). Worked case (hand): private car of net weight 1 100 kg -> 300 fee units x K0.40 = K120 a year; 1 700 kg -> 500 x 0.40 = K200; motor-cycle 50 x 0.40 = K20. -/

namespace ZmGlobal
open TaxKernel TaxKernel.Global


def roadTaxTaxes : List VehicleTax := [{ name := "Motor vehicle licence tax (private motor car, by net weight)", kinds := ["car"], parts := [(.massKg, QtyTable.ofCeilings [(800, 80), (1000, 100), (1200, 120), (1400, 140), (1600, 160)] 200)], proRata := false, statute := "Road Traffic Act 2002 s. 42 and Second Schedule item 6: 200 / 250 / 300 / 350 / 400 / 500 fee units by net weight (bands to 800, 1000, 1200, 1400, 1600 kg; above), fee unit K0.40 (SI 25 of 2024)" }, { name := "Motor vehicle licence tax (motor-cycle)", kinds := ["motorcycle"], fixed := 20, proRata := false, statute := "Road Traffic Act 2002 s. 42 and Second Schedule item 3: 50 fee units, fee unit K0.40" }]

def roadTax : Family :=
  vehicleTaxFamily "Motor vehicle licence tax ('road tax': private motor cars by net weight, motor-cycles; in fee units)" roadTaxTaxes

def roadTaxT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t0\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t0\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"massKg\": 1100, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((roadTax.run [] roadTaxT0 []).map (·.due)) == [120]
def roadTaxT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 400000, \"massKg\": 1700, \"fuel\": \"diesel\", \"firstRegYear\": 2021}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((roadTax.run [] roadTaxT1 []).map (·.due)) == [200]
def roadTaxT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t2\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t2\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"motorcycle\", \"value\": 30000, \"fuel\": \"petrol\", \"firstRegYear\": 2022}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((roadTax.run [] roadTaxT2 []).map (·.due)) == [20]
def roadTaxT3 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t3\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t3\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 120000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 150000, \"fuel\": \"petrol\", \"firstRegYear\": 2018}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((roadTax.run [] roadTaxT3 []).map (·.due)) == []

/-! ## Carbon emission surtax (5200; 2025 fix, zm 12)
Customs and Excise Act (Cap. 322) as amended by the Customs and Excise (Amendment) Act No. 25 of 2022 (assent 23.12.2022),
schedule "Carbon emissions from vehicles" of headings EX 87.01 (tractor units), 87.02, 87.03 and 87.04, other than vehicles
using non-pollutant energy, ambulances and prison vans: an annual surtax by engine capacity of 616 (to 1500 cc), 1 232
(1501-2000 cc), 1 760 (2001-3000 cc) and 2 420 (above 3000 cc) fee units; fee unit 40 ngwee (SI 25 of 2024, as above):
K246.40, K492.80, K704, K968, charged here in whole kwacha rounded down (246, 492, 704, 968). Electric and hydrogen
vehicles and motor-cycles (87.11) are outside it; a vehicle without its engine capacity is listed (incomplete). The Acts No. 11
and No. 18 of 2025 do not touch the schedule; a 2024 amending Act was not captured (B). -/
def carbonTaxes : List VehicleTax := [{ name := "Carbon emission surtax on motor vehicles", kinds := ["car", "van", "truck", "bus"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], parts := [(.engineCcm, QtyTable.ofCeilings [(1500, 246), (2000, 492), (3000, 704)] 968)], proRata := false, statute := "Customs and Excise Act as amended by Act No. 25 of 2022, schedule 'Carbon emissions from vehicles': 616 / 1232 / 1760 / 2420 fee units by engine capacity (to 1500, 2000, 3000 cc; above), fee unit K0.40 (SI 25 of 2024)" }]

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
#guard ((carbon.run [] carbonT7 []).map (·.due)) == []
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
