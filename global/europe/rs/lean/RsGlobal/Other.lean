import RsGlobal.Pit
import TaxKernel.Global2.Vehicle

/-!
# RS 2025 & 2026: 5200 Porez na upotrebu motornih vozila (national)

Source: Закон о порезима на употребу, држање и ношење добара ("Сл. гласник РС", бр. 26/2001 ... 92/2023,
101/2024 - усклађени дин. изн., 118/2025 - усклађени дин. изн.):
* 2025 text & indexed amounts (in force 01.01.2025–31.12.2025, СГ РС 101/2024):
  an archived copy 2025-06-21 capture of paragraf.rs (`owners/RS/law/paragraf_zpu_wb20250621.html`).
* 2026 text & indexed amounts (in force 01.01.2026–31.12.2026, СГ РС 118/2025):
  paragraf.rs fetched 2026-11-26 (`owners/RS/law/paragraf_zpu.html`).

Operative provisions (both years, national central-budget revenue per čl. 1a):
* čl. 2–3: levied on registration of passenger cars (`putnička vozila`) and motorcycles (`motocikli`,
  `motocikli sa bočnim sedištem`, `teški tricikli`), paid by the legal or natural person in whose name
  the vehicle is registered.
* čl. 4 st. 1: fixed annual amounts by engine displacement (`cm³`):
  - Passenger cars (1. Putnička vozila):
    * 2025 (СГ 101/2024): ≤1150: 1.860; ≤1300: 3.640; ≤1600: 8.010; ≤2000: 16.430; ≤2500: 81.200; ≤3000: 164.510; >3000: 340.040
    * 2026 (СГ 118/2025): ≤1150: 1.910; ≤1300: 3.740; ≤1600: 8.230; ≤2000: 16.890; ≤2500: 83.470; ≤3000: 169.120; >3000: 349.560
  - Motorcycles (2. Motocikli):
    * 2025 (СГ 101/2024): ≤125: 2.170; ≤250: 3.640; ≤500: 5.480; ≤750: 10.960; ≤1100: 13.400; >1100: 19.170
    * 2026 (СГ 118/2025): ≤125: 2.230; ≤250: 3.740; ≤500: 5.630; ≤750: 11.270; ≤1100: 13.780; >1100: 19.710
* čl. 4 st. 3–5 (age reductions):
  - Cars ≤ 2.000 cm³ and all motorcycles: >5 to 8 completed years −15 %; >8 to 10 years −25 %; >10 years −40 %; ≥20 years: 20 % of prescribed amount (−80 %).
  - Cars > 2.000 cm³: >5 to 8 completed years −25 %; >8 to 10 years −40 %; >10 years −65 %; ≥20 years: 20 % of prescribed amount (−80 %).
* čl. 4 st. 6: motorcycles registered for less than one year are pro-rated by months; passenger cars pay the full annual amount (čl. 4 st. 2, čl. 5a st. 1).
* čl. 5 st. 1 tač. 6): full exemption for exclusively electric and hybrid vehicles ("čiji pogon je isključivo električni, odnosno čiji je jedan od pogona električni (hibridna vozila)").
-/

namespace RsGlobal.Other
open TaxKernel TaxKernel.Global

def iceFuels : List VehicleFuel := [.petrol, .diesel, .lpg, .cng, .hydrogen, .other]
def exemptFuels : List VehicleFuel := [.electric, .hybrid, .pluginHybrid]

def ageSmall : List (Int × Int) := [(0, 10000), (6, 8500), (9, 7500), (11, 6000), (20, 2000)]
def ageLarge : List (Int × Int) := [(0, 10000), (6, 7500), (9, 6000), (11, 3500), (20, 2000)]

def carSmall25 : QtyTable := QtyTable.ofCeilings [(1150, 1860), (1300, 3640), (1600, 8010)] 16430
def carLarge25 : QtyTable := QtyTable.ofCeilings [(2500, 81200), (3000, 164510)] 340040
def moto25 : QtyTable := QtyTable.ofCeilings [(125, 2170), (250, 3640), (500, 5480), (750, 10960), (1100, 13400)] 19170

def carSmall26 : QtyTable := QtyTable.ofCeilings [(1150, 1910), (1300, 3740), (1600, 8230)] 16890
def carLarge26 : QtyTable := QtyTable.ofCeilings [(2500, 83470), (3000, 169120)] 349560
def moto26 : QtyTable := QtyTable.ofCeilings [(125, 2230), (250, 3740), (500, 5630), (750, 11270), (1100, 13780)] 19710

def mkVehTaxes (yrTag : String) (carS carL moto : QtyTable) : List VehicleTax :=
  [{ name := "Porez na upotrebu motornih vozila (electric/hybrid exempt)",
     oecd := .useOfGoods, occasion := .annual,
     kinds := [.car, .motorcycle], fuels := exemptFuels,
     fixed := 0, parts := [], ageFactors := [], proRata := false,
     round := Rule.unitHalfUp, level := .central,
     statute := s!"Zakon o porezima na upotrebu, držanje i nošenje dobara čl. 5 st. 1 tač. 6) ({yrTag}): electric and hybrid vehicles exempt" },
   { name := "Porez na upotrebu motornih vozila",
     oecd := .useOfGoods, occasion := .annual,
     kinds := [.car], fuels := iceFuels,
     when := [(.engineCcm, -1, 2000)],
     parts := [(.engineCcm, carS)], ageFactors := ageSmall, proRata := false,
     round := Rule.unitHalfUp, level := .central,
     statute := s!"Zakon o porezima na upotrebu, držanje i nošenje dobara čl. 2, 4 st. 1 t. 1, st. 3, st. 5 ({yrTag}): passenger car ≤ 2000 cm³" },
   { name := "Porez na upotrebu motornih vozila",
     oecd := .useOfGoods, occasion := .annual,
     kinds := [.car], fuels := iceFuels,
     when := [(.engineCcm, 2000, VehicleTax.noBound)],
     parts := [(.engineCcm, carL)], ageFactors := ageLarge, proRata := false,
     round := Rule.unitHalfUp, level := .central,
     statute := s!"Zakon o porezima na upotrebu, držanje i nošenje dobara čl. 2, 4 st. 1 t. 1, st. 4, st. 5 ({yrTag}): passenger car > 2000 cm³" },
   { name := "Porez na upotrebu motornih vozila",
     oecd := .useOfGoods, occasion := .annual,
     kinds := [.motorcycle], fuels := iceFuels,
     parts := [(.engineCcm, moto)], ageFactors := ageSmall, proRata := true,
     round := Rule.unitHalfUp, level := .central,
     statute := s!"Zakon o porezima na upotrebu, držanje i nošenje dobara čl. 2, 4 st. 1 t. 2, st. 3, st. 5–6 ({yrTag}): motorcycle" }]

def vehTaxes25 : List VehicleTax := mkVehTaxes "2025, Sl. glasnik RS 101/2024" carSmall25 carLarge25 moto25
def vehTaxes26 : List VehicleTax := mkVehTaxes "2026, Sl. glasnik RS 118/2025" carSmall26 carLarge26 moto26

def family25 : Family := vehicleTaxFamily "Porez na upotrebu motornih vozila" vehTaxes25 (firstOnly := true)
def family26 : Family := vehicleTaxFamily "Porez na upotrebu motornih vozila" vehTaxes26 (firstOnly := true)

def families : List Family := [family25]

def absent : List Absent := []

def notes : List String :=
  ["RS 5200: Porez na upotrebu motornih vozila (Zakon o porezima na upotrebu, držanje i nošenje dobara čl. 1a, 2–5; 2025 Sl. glasnik RS 101/2024, 2026 Sl. glasnik RS 118/2025; national)"]

set_option linter.unusedVariables false in
def unsupportedFor (ts : List VehicleTax) (args : List String) (g : CanonGlobal) : List String :=
  vehicleTaxUnknown "Porez na upotrebu motornih vozila" ts g
  ++ vehicleTaxUnmatched "Porez na upotrebu motornih vozila" ts g
  ++ (if !g.vehicles.isEmpty then ["5200 Porez na upotrebu motornih vozila: disability/ambulance/police exemptions (čl. 5 st. 1 t. 1–5) and 50 % taxi/driving-school reduction (čl. 5 st. 3) not modelled"] else [])
  ++ ["6000 Other taxes: not modelled (grade C: registry row: no other notable tax; no provision read)"]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  unsupportedFor vehTaxes25 args g

def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  unsupportedFor vehTaxes26 args g

-- 2025 & 2026 boundary guards (passenger cars ≤2000 & >2000 cm³, age tiers 5/6/9/11/20, electric/hybrid exempt, motorcycles pro-rata)
private def v25 (k : String) (cc : Int) (f : VehicleFuel) (fr : Nat) (m : Nat := 12) : CanonGlobal :=
  { id := "v", year := 2025, entity := .household, household := { id := "v" },
    assets := [{ kind := .vehicle, value := 0 }],
    raw := Lean.Json.mkObj [("assets", Lean.Json.arr #[Lean.Json.mkObj [
      ("kind", "vehicle"), ("vehicleKind", k), ("engineCcm", cc), ("fuel", f.name), ("firstRegYear", fr), ("months", m)]])] }

private def v26 (k : String) (cc : Int) (f : VehicleFuel) (fr : Nat) (m : Nat := 12) : CanonGlobal :=
  { v25 k cc f fr m with year := 2026 }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vehicleTaxCharges vehTaxes25 (v25 "car" 1598 .petrol 2022) true).map (·.due) == [8010]
#guard (vehicleTaxCharges vehTaxes25 (v25 "car" 1998 .diesel 2019) true).map (·.due) == [13966] -- 16430 * 85% = 13965.5 -> 13966
#guard (vehicleTaxCharges vehTaxes25 (v25 "car" 2498 .diesel 2019) true).map (·.due) == [60900] -- 81200 * 75%
#guard (vehicleTaxCharges vehTaxes25 (v25 "car" 3200 .petrol 2014) true).map (·.due) == [119014] -- 340040 * 35%
#guard (vehicleTaxCharges vehTaxes25 (v25 "car" 3200 .petrol 2005) true).map (·.due) == [68008] -- 340040 * 20%
#guard (vehicleTaxCharges vehTaxes25 (v25 "car" 1998 .hybrid 2022) true).map (·.due) == [0]
#guard (vehicleTaxCharges vehTaxes25 (v25 "car" 0 .electric 2024) true).map (·.due) == [0]
#guard (vehicleTaxCharges vehTaxes25 (v25 "motorcycle" 600 .petrol 2023 6) true).map (·.due) == [5480] -- 10960 * 6/12
#guard (vehicleTaxCharges vehTaxes26 (v26 "car" 1598 .petrol 2023) true).map (·.due) == [8230]
#guard (vehicleTaxCharges vehTaxes26 (v26 "car" 2498 .diesel 2020) true).map (·.due) == [62603] -- 83470 * 75% = 62602.5 -> 62603
#guard (vehicleTaxCharges vehTaxes26 (v26 "car" 3200 .petrol 2025) true).map (·.due) == [349560]
#guard (vehicleTaxCharges vehTaxes26 (v26 "car" 1998 .pluginHybrid 2024) true).map (·.due) == [0]
#guard (vehicleTaxCharges vehTaxes26 (v26 "motorcycle" 1200 .petrol 2024 6) true).map (·.due) == [9855] -- 19710 * 6/12

end RsGlobal.Other

-- B7 statute tests: begin (dinars, 2026; expected values by arithmetic from the anchored age reductions (RsGlobal/Anchors.lean) and the 2026 amounts of čl. 4 st. 1 (Sl. glasnik RS 118/2025); not the model's output)
section B7Age
open TaxKernel TaxKernel.Global
private def b7v (cc : Int) (f : VehicleFuel) (fr : Nat) : CanonGlobal :=
  { id := "v", year := 2026, entity := .household, household := { id := "v" },
    assets := [{ kind := .vehicle, value := 0 }],
    raw := Lean.Json.mkObj [("assets", Lean.Json.arr #[Lean.Json.mkObj [
      ("kind", "vehicle"), ("vehicleKind", "car"), ("engineCcm", cc), ("fuel", f.name), ("firstRegYear", fr), ("months", (12 : Nat))]])] }
/- Zakon o porezima na upotrebu, držanje i nošenje dobara čl. 4 st. 1 (2026): a car of 1 300 cm³ 3 740, of 3 000 cm³
   169 120 dinars; st. 3: up to 2 000 cm³ less 15 % after 5 to 8 years, 25 % after 8 to 10, 40 % after 10; st. 4: above
   2 000 cm³ less 25 / 40 / 65 %; st. 5: 20 % of the amount from 20 years; čl. 5 st. 1 t. 6: electric exempt.
   1 300 cm³ first registered 2024 / 2019 / 2017 / 2013 / 2004: 3 740 / 3 179 / 2 805 / 2 244 / 748;
   2 800 cm³ 2019 / 2017 / 2013 / 2004: 126 840 / 101 472 / 59 192 / 33 824. -/
-- provenance: statute (čl. 4 st. 3-5, via anchors anchor_RsGlobal_Other_ageSmall_2026 / anchor_RsGlobal_Other_ageLarge_2026)
#guard [2024, 2019, 2017, 2013, 2004].map (fun fr => (vehicleTaxCharges (RsGlobal.Other.mkVehTaxes "2026" RsGlobal.Other.carSmall26 RsGlobal.Other.carLarge26 RsGlobal.Other.moto26) (b7v 1300 .petrol fr) true).map (·.due)) == [[3740], [3179], [2805], [2244], [748]]
#guard [2019, 2017, 2013, 2004].map (fun fr => (vehicleTaxCharges (RsGlobal.Other.mkVehTaxes "2026" RsGlobal.Other.carSmall26 RsGlobal.Other.carLarge26 RsGlobal.Other.moto26) (b7v 2800 .diesel fr) true).map (·.due)) == [[126840], [101472], [59192], [33824]]
end B7Age
-- B7 statute tests: end
