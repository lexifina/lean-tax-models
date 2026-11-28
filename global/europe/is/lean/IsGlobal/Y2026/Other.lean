import IsGlobal.Other

/-! Iceland 2026: 5200 bifreiðagjald (is 7). Lög nr. 39/1988 um bifreiðagjald 2. gr.
with the 2026 amounts (skatturinn.is, Bifreiðagjald, read 2026-11-22: "Bifreiðagjald er 21.260 kr. á hvoru
gjaldtímabili"; NEDC umfram 168 g/km 188 kr.; WLTP umfram 204 g/km 154 kr.; above 3 500 kg 73 795 kr. + 3,10 kr. per kg,
at most 115 460 kr., L. 99/2025 15. gr.), two periods a year (amounts below are a whole year: twice the period's). The 25-year exemption
(4. gr. 1. mgr. c) is read as in the 2025 model (first registered more than 25 years before the year: to 2000). -/
namespace IsGlobal.Y2026.Other
open TaxKernel TaxKernel.Global IsGlobal.Other

def p13isVeh26 : List VehicleTax :=
  [ p13isRow "4. gr. 1. mgr. c (older than 25 years: exempt)" [] 0 2000 [] 0 [],
    p13isRow "4. gr. 2. mgr. b (electric, hydrogen) and a (methane): the 2. gr. minimum, 2026 amount (skatturinn.is Bifreiðagjald 2026 (is 7))" [.electric, .hydrogen, .cng] 2001 0 [] 42520 [],
    p13isRow "2. gr. 1. mgr., 4. málsl.: own weight above 3 500 kg, 2026 amounts (skatturinn.is Bifreiðagjald 2026 (is 7))" [] 2001 0 [(.massKg, 3500, -1)] 147590
      [(.massKg, { steps := [(3500, 620)], den := 100 })] 230920, -- L. 39/1988 2. gr. 4. mgr. as amended by L. 99/2025 15. gr.: 115.460 kr. per period, two periods
    p13isRow "2. gr. 1. mgr.: WLTP CO2 (samræmda prófunaraðferðin), up to 204 g, 2026 amounts (skatturinn.is Bifreiðagjald 2026 (is 7))" [] 2019 0 [] 42520 [(.co2GKm, { steps := [(204, 308)] })],
    p13isRow "2. gr. 1. mgr.: NEDC CO2 (evrópska aksturslotan), up to 168 g, 2026 amounts (skatturinn.is Bifreiðagjald 2026 (is 7))" [] 2001 2018 [] 42520 [(.co2GKm, { steps := [(168, 376)] })] ]

def families : List Family :=
  [{ name := "5200 Bifreiðagjald (13)", covers := [.useOfGoods],
     run := fun _ g _ => vehicleTaxCharges p13isVeh26 g (firstOnly := true) }]

def notes26 (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Bifreiðagjald" p13isVeh26 g).isEmpty then ["5200 Bifreiðagjald: a vehicle lacks an attribute the rate needs (incomplete)"] else [])
  ++ (if !(vehicleTaxUnmatched "Bifreiðagjald" p13isVeh26 g).isEmpty then ["5200 Bifreiðagjald: a vehicle no rule reaches: motorcycles, trailers and vehicles without registered CO2 (incomplete)"] else [])

/-- the first rule that computes `v` in year `y` (charges are `firstOnly`) -/
def isDue26 (ts : List VehicleTax) (y : Nat) (v : Vehicle) : Int :=
  match ts.find? (·.computes y v) with
  | some t => t.amount y v
  | none => -1

-- guards: NEDC car 2015, 200 g/km: 2026 42 520 + 32 x 376 = 54 552 (2025: 41 000 + 32 x 362 = 52 584); WLTP 2022,
-- 250 g/km: 42 520 + 46 x 308 = 56 688; electric 42 520; 5 000 kg (2015): 147 590 + 1 500 x 6,20 = 156 890; capped at
-- 230 920; first registered 2000: exempt in 2026 (taxed in 2025)
#guard isDue26 p13isVeh26 2026 { kind := "car", fuel := .petrol, co2GKm := 200, firstRegYear := 2015 } == 54552
#guard isDue26 IsGlobal.Other.p13isVeh 2025 { kind := "car", fuel := .petrol, co2GKm := 200, firstRegYear := 2015 } == 52584
#guard isDue26 p13isVeh26 2026 { kind := "car", fuel := .petrol, co2GKm := 250, firstRegYear := 2022 } == 56688
#guard isDue26 p13isVeh26 2026 { kind := "car", fuel := .electric, firstRegYear := 2022 } == 42520
#guard isDue26 p13isVeh26 2026 { kind := "truck", fuel := .diesel, massKg := 5000, co2GKm := 300, firstRegYear := 2015 } == 156890
#guard isDue26 p13isVeh26 2026 { kind := "truck", fuel := .diesel, massKg := 30000, co2GKm := 300, firstRegYear := 2015 } == 230920
#guard isDue26 p13isVeh26 2026 { kind := "car", fuel := .petrol, co2GKm := 200, firstRegYear := 2000 } == 0
#guard isDue26 IsGlobal.Other.p13isVeh 2025 { kind := "car", fuel := .petrol, co2GKm := 200, firstRegYear := 2000 } > 0

end IsGlobal.Y2026.Other
