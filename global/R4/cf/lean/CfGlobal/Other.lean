import R4Common
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # CF 2025: Other (P3-P7; generated from specs/pkgs/cf.json and owners/CF/generators/vehicle_scope_config.json)

Contribution des patentes (rate of the turnover class on the whole turnover) (CGI 2017 mis à jour 2023 art. 189; LF 2025, LFR 2024-2025 and LF 2026 as held contain no patente amendment (budget pages only partly OCR'd)): art. 189: the patente is a rate on the previous year's declared turnover, by class: 4th class 30-100 M 1,00 %; 3rd class 100 000 001 to 1 bn 0,60 %; 2nd class 1 000 000 001 to 10 bn 0,45 %; 1st class above 10 bn 0,20 % (rate of the class on the whole turnover).

Taxe de circulation des véhicules à moteur (by fiscal horsepower) (CGI 2017 mis à jour 2023 art. 245 bis, 245 bis 1 (LF 2018)): art. 245 bis 1: category B 0-3 CV 15 000 F, C 4-7 CV 20 000, D 8-10 CV 40 000, E 11-12 CV 50 000, F 13-15 CV 60 000, G 16 CV and more 75 000. -/

namespace CfGlobal
open TaxKernel TaxKernel.Global

def patente : Family :=
  R4.licenceFamily .useOfGoods "Contribution des patentes (rate of the turnover class on the whole turnover)" { tiers := [{ ceil := 100000000, ppm := 10000, floor := 0, cap := (-1), add := (0) }, { ceil := 1000000000, ppm := 6000, floor := 0, cap := (-1), add := (0) }, { ceil := 10000000000, ppm := 4500, floor := 0, cap := (-1), add := (0) }], top := { ceil := 0, ppm := 2000, floor := 0, cap := (-1), add := (0) }, fromTurnover := (30000000) } "CGI 2017 mis à jour 2023 art. 189; LF 2025, LFR 2024-2025 and LF 2026 as held contain no patente amendment (budget pages only partly OCR'd)"

def patenteT0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 3000000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((patente.run [] patenteT0 []).map (·.due)) == [13500000]
def patenteT1 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 12000000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((patente.run [] patenteT1 []).map (·.due)) == [24000000]
def patenteT2 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 50000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((patente.run [] patenteT2 []).map (·.due)) == [500000]
def patenteT3 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 20000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((patente.run [] patenteT3 []).map (·.due)) == []

/-- Match the original helper's household assets or company vehicle list. -/
def cfVehicleList (g : CanonGlobal) : List Vehicle :=
  let xs := if g.entity == .company then R4.arrOf (R4.companyJson g) "vehicles"
    else (R4.arrOf g.raw "assets").filter (fun a => TaxKernel.K.«kind».str a == "vehicle")
  xs.map fun j => Vehicle.ofJson j g.year (kindKey := if g.entity == .company then "kind" else "vehicleKind")

def cfVehicleClassKnown (v : Vehicle) : Bool :=
  ([.car, .van, .truck, .bus] : List TaxKernel.Global.VehicleKind).contains v.kind && v.fiscalHp >= 0

/-- Do not price a motorcycle or unknown class under the car horsepower tariff. -/
def scopeVehicle (f : Family) : Family :=
  { f with run := fun args g prev =>
    let knownHp := (cfVehicleList g).zipIdx.filter (fun (v, _) => v.fiscalHp >= 0)
    let selected := ((f.run args g prev).zip knownHp).filter (fun (_, (v, _)) => cfVehicleClassKnown v)
    selected.map fun (ch, (v, i)) => { ch with event := s!"vehicle {i + 1} ({v.fiscalHp} CV)" } }

def tcvm : Family :=
  scopeVehicle (R4.vehicleFamily "Taxe de circulation des véhicules à moteur (by fiscal horsepower)" { bands := [(3, 15000), (7, 20000), (10, 40000), (12, 50000), (15, 60000)], top := 75000 } none "CGI 2017 mis à jour 2023 art. 245 bis, 245 bis 1 (LF 2018)")

def tcvmT0 : CanonGlobal := { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\": [{\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 9}, {\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 16}]}").toOption.getD Lean.Json.null }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((tcvm.run [] tcvmT0 []).map (·.due)) == [40000, 75000]

def otherNotes (g : CanonGlobal) : List String :=
  if (cfVehicleList g).any (fun v => !cfVehicleClassKnown v) then
    ["5200 vehicle circulation: motorcycle, unsupported vehicle class or missing fiscal horsepower not computed (CGI art. 245 bis)"] else []

def tcvmA0 : CanonGlobal := { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\": [{\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 2}, {\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 5}, {\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 11}, {\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 13}]}").toOption.getD Lean.Json.null }
-- provenance: statute (CGI 2017 éd. 2023 art. 245 bis 1: cat. B 0-3 CV 15 000; C 4-7 CV 20 000; E 11-12 CV 50 000; F 13-15 CV 60 000 F CFA)
#guard ((tcvm.run [] tcvmA0 []).map (·.due)) == [15000, 20000, 50000, 60000]

def patenteA0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 437650000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
-- provenance: statute (CGI 2017 éd. 2023 art. 189: 3ème classe, CA 100 000 001 à 1 milliard, 0,60 %: 437 650 000 x 0,006 = 2 625 900)
#guard ((patente.run [] patenteA0 []).map (·.due)) == [2625900]

def patenteA1 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 4321000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
-- provenance: statute (CGI 2017 éd. 2023 art. 189: 2ème classe, CA 1 000 000 001 à 10 milliards, 0,45 %: 4 321 000 000 x 0,0045 = 19 444 500)
#guard ((patente.run [] patenteA1 []).map (·.due)) == [19444500]

end CfGlobal
