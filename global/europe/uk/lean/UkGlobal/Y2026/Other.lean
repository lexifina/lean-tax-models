import UkGlobal.Other

/-! # United Kingdom 2026-27: 5200 Vehicle excise duty (licences from 1 April 2026)

VERA 1994 Sch. 1 as amended by FA 2026 s. 92 (legislation.gov.uk; research uk.json and RESEARCH_ERRATA 2026-11-22, A):
* para. 1GC Table 1 (first licence, cars first registered from 1 April 2017): 0 g £10, to 50 £115, to 75 £135, to 90 £280,
  to 100 £365, to 110 £405, to 130 £455, to 150 £560, to 170 £1,410, to 190 £2,270, to 225 £3,420, to 255 £4,850, above £5,690;
* para. 1GD standard rate £200 (was £195); para. 1GE expensive-car rate £640 (was £620); para. 1GE (1) (a) threshold
  £50,000 for zero-emission cars (CO2 0 g/km), £40,000 otherwise;
* para. 1B table: £20 to 110 g, £35 to 120, £170, £200, £225, £275, £325, £360, £410, £445, £760 (225-255), £790 above;
  £445 in the last two rows for cars first registered before 23 March 2006;
* para. 1 general rate £230 (to 1,549 cc or electric) / £375.
The 2025 rules' shape is kept (same attributes, same simplifications); the "less than six years" window of para. 1GE
moves one calendar year (first registration from 2021 instead of 2020). Builder 2. -/

namespace UkGlobal.Y2026.Other
open TaxKernel TaxKernel.Global UkGlobal.Other

def first26 : QtyTable := QtyTable.ofCeilings [(0, 10), (50, 115), (75, 135), (90, 280), (100, 365), (110, 405), (130, 455), (150, 560), (170, 1410), (190, 2270), (225, 3420), (255, 4850)] 5690
def t1B26 : QtyTable := QtyTable.ofCeilings [(100, 20), (110, 20), (120, 35), (130, 170), (140, 200), (150, 225), (165, 275), (175, 325), (185, 360), (200, 410), (225, 445), (255, 760)] 790
def t1B06_26 : QtyTable := QtyTable.ofCeilings [(100, 20), (110, 20), (120, 35), (130, 170), (140, 200), (150, 225), (165, 275), (175, 325), (185, 360), (200, 410), (225, 445), (255, 445)] 445

def s26 : String := "; 2026-27: FA 2026 s. 92 (licences from 1.4.2026; legislation.gov.uk)"
def r (i : Nat) : VehicleTax := p9ukVed[i]!

def ved26 : List VehicleTax :=
  [{ r 0 with
      parts := [(.co2GKm, first26)]
      statute := (r 0).statute ++ s26 },
   { r 1 with
      regFrom := 2021
      fixed := 640
      statute := (r 1).statute ++ s26 ++ ": £640" },
   { r 2 with
      regTo := 2020
      fixed := 200
      statute := (r 2).statute ++ s26 ++ ": £200" },
   { r 3 with
      regFrom := 2021
      fixed := 200
      statute := (r 3).statute ++ s26 ++ ": £200" },
   { r 4 with
      regFrom := 2021
      fixed := 200
      statute := (r 4).statute ++ s26 ++ ": £200" },
   { r 3 with
      regFrom := 2025
      fixed := 200
      when := [(.listPrice, -1, 50000), (.co2GKm, -1, 0)]
      statute := "VERA 1994 Sch. 1 para. 1GD, 1GE (1) (a) as amended by FA 2026 s. 92: zero-emission car, price not above £50,000: £200" },
   { r 1 with
      regFrom := 2025
      fixed := 640
      when := [(.listPrice, 50000, VehicleTax.noBound), (.co2GKm, -1, 0)]
      statute := "VERA 1994 Sch. 1 para. 1GE (1) (a), (2) as amended by FA 2026 s. 92: zero-emission car, price above £50,000: £640" },
   { r 5 with
      parts := [(.co2GKm, t1B06_26)]
      statute := (r 5).statute ++ s26 },
   { r 6 with
      parts := [(.co2GKm, t1B26)]
      statute := (r 6).statute ++ s26 },
   { r 7 with
      fixed := 230
      statute := (r 7).statute ++ s26 ++ ": £230" },
   { r 8 with
      fixed := 230
      statute := (r 8).statute ++ s26 ++ ": £230" },
   { r 9 with
      fixed := 375
      statute := (r 9).statute ++ s26 ++ ": £375" }]

set_option linter.unusedVariables false in
/-- The 2026-27 notes (the 2025 notes name 2025-26 amounts). -/
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Vehicle excise duty" ved26 g).isEmpty then ["5200 Vehicle excise duty: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Vehicle excise duty" ved26 g).isEmpty then ["5200 Vehicle excise duty 2026-27: a vehicle no rule reaches (cars first registered before 1985, vehicles other than cars) (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.fuel == .diesel && v.newReg) then ["5200 Vehicle excise duty: a new diesel car is taken as meeting Euro 6d (Table 2 for other diesels not applied)"] else [])
  ++ (if g.vehicles.any (fun v => v.firstRegYear == 2020 || v.firstRegYear == 2021 || v.firstRegYear == 2025 || v.firstRegYear == 2017) then ["5200 Vehicle excise duty 2026-27: registration-date boundaries (para. 1GE six years, 1 April 2017, 1 April 2025 zero-emission rules) taken by calendar year"] else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Vehicle excise duty (pass 9)", covers := [.useOfGoods],
     run := fun args g prev => vehicleTaxCharges ved26 g (firstOnly := true) }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p9ukVed.length == 10
#guard first26.amount 0 == 10 && first26.amount 120 == 455 && first26.amount 300 == 5690
#guard p9ukFirst.amount 120 == 440
#guard t1B26.amount 150 == 225 && p9uk1B.amount 150 == 215
#guard t1B26.amount 300 == 790 && t1B06_26.amount 300 == 445
#guard ((r 2).regFrom, (r 2).regTo, (r 2).fixed) == (2017, 2019, 195)
#guard ((r 7).fixed, (r 8).fixed, (r 9).fixed) == (220, 220, 360)
/-- The first 2026 rule that reaches a vehicle, and its amount. -/
def due26 (v : Vehicle) : Option Int := (ved26.find? (·.selects 2026 v)).map (·.amount 2026 v)
-- a petrol car first registered in 2022, list price £30,000: £200 (2025-26: £195); list price £60,000: £640
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard due26 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2022, listPrice := 30000 } == some 200
#guard due26 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2022, listPrice := 60000 } == some 640
-- zero-emission car first registered in 2025: £45,000 -> £200, £60,000 -> £640; a 1990 car of 2 000 cc: £375
#guard due26 { kind := "car", co2GKm := 0, fuel := .electric, firstRegYear := 2025, listPrice := 45000 } == some 200
#guard due26 { kind := "car", co2GKm := 0, fuel := .electric, firstRegYear := 2025, listPrice := 60000 } == some 640
#guard due26 { kind := "car", fuel := .petrol, firstRegYear := 1990, engineCcm := 2000 } == some 375
-- a new 2026 car of 120 g/km, first licence: £455
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard due26 { kind := "car", co2GKm := 120, fuel := .petrol, firstRegYear := 2026, newReg := true, listPrice := 30000 } == some 455

end UkGlobal.Y2026.Other

-- B1 statute tests: begin (VERA 1994 Sch. 1, law/vera1994_sch1_current_20261211.txt; expected rates are the printed tables, not the model output)
-- provenance: statute (VERA 1994 Sch. 1 para. 1GC (2), Table 1 « vehicles other than higher rate diesel vehicles », as substituted by FA 2026 s. 92 (5): first vehicle licence; rows (exceeding, not exceeding, £): 0-0: 10; 0-50: 115; 50-75: 135; 75-90: 280; 90-100: 365; 100-110: 405; 110-130: 455; 130-150: 560; 150-170: 1410; 170-190: 2270; 190-225: 3420; 225-255: 4850; 255-—: 5690, quoted)
#guard ([0, 1, 50, 51, 75, 76, 90, 91, 100, 101, 110, 111, 130, 131, 150, 151, 170, 171, 190, 191, 225, 226, 255, 256, 355].map fun (g : Int) => UkGlobal.Y2026.Other.first26.amount g) == [10, 115, 115, 135, 135, 280, 280, 365, 365, 405, 405, 455, 455, 560, 560, 1410, 1410, 2270, 2270, 3420, 3420, 4850, 4850, 5690, 5690]
-- provenance: statute (VERA 1994 Sch. 1 para. 1B table as substituted by FA 2026 s. 92 (3): « Exceeding or, in the first row, equal to or exceeding » / « Not exceeding » / « Rate »; rows (exceeding, not exceeding, £): 0-100: 20; 100-110: 20; 110-120: 35; 120-130: 170; 130-140: 200; 140-150: 225; 150-165: 275; 165-175: 325; 175-185: 360; 185-200: 410; 200-225: 445; 225-255: 760; 255-—: 790, quoted)
#guard ([0, 100, 101, 110, 111, 120, 121, 130, 131, 140, 141, 150, 151, 165, 166, 175, 176, 185, 186, 200, 201, 225, 226, 255, 256, 355].map fun (g : Int) => UkGlobal.Y2026.Other.t1B26.amount g) == [20, 20, 20, 20, 35, 35, 170, 170, 200, 200, 225, 225, 275, 275, 325, 325, 360, 360, 410, 410, 445, 445, 760, 760, 790, 790]
-- provenance: statute (VERA 1994 Sch. 1 para. 1B: vehicles first registered before 23 March 2006 « as if, in column (3), in the last two rows, “445” were substituted for “760” and “790” »; rows (exceeding, not exceeding, £): 0-100: 20; 100-110: 20; 110-120: 35; 120-130: 170; 130-140: 200; 140-150: 225; 150-165: 275; 165-175: 325; 175-185: 360; 185-200: 410; 200-225: 445; 225-255: 445; 255-—: 445, quoted)
#guard ([0, 100, 101, 110, 111, 120, 121, 130, 131, 140, 141, 150, 151, 165, 166, 175, 176, 185, 186, 200, 201, 225, 226, 255, 256, 355].map fun (g : Int) => UkGlobal.Y2026.Other.t1B06_26.amount g) == [20, 20, 20, 20, 35, 35, 170, 170, 200, 200, 225, 225, 275, 275, 325, 325, 360, 360, 410, 410, 445, 445, 445, 445, 445, 445]
-- B1 statute tests: end
