import MyGlobal.Model
import TaxKernel.Global2
import MyGlobal.Y2026.TableAnchorsEv

/-! # Malaysia 2026: licence fee of electric cars by motor power (5200; builder X2, research my 6, reviewer RC1, A)

Motor Vehicles (Registration and Licensing) (Amendment) Rules 2025, P.U.(A) 464/2025 (gazetted 29.12.2025, in force 1.1.2026):
the Fourth Schedule of the Motor Vehicles (Registration and Licensing) Rules 1959 [L.N. 173/1959] item 11(8)(b) (Part I, West
Malaysia; item 11(7)(b) of Part II, Sabah, with the same table) is substituted by an annual fee for "vehicles other than a
motorcycle" by the power of the electric motor in watts: RM 20 for 50,000 W or less, then ten-kilowatt steps (RM 30 to 60,000 W,
40 to 70,000 W, ... RM 14,415 from 1,000,001 to 1,010,000 W, RM 20,000 from 1,010,001 W); items 11(8)(c) and 11(7)(c) are
deleted. The table is a kernel `QtyTable` on `engineKw` in started ten-kilowatt steps (whole kW: a motor of 50.5 kW is not
representable and must be given as 51). A "car" is read as a vehicle other than a motorcycle (other kinds are listed, no rule);
the electric table applies from 1.1.2026 only: the 2025 treatment of electric cars (item 11(8)(c), deleted) was not read, so
2025 stays "electric vehicles not modelled". The petrol and diesel (cc) schedule is unchanged in 2026 as read from the lom.agc.gov.my
P.U.(A) list for 2025-26 (the only licensing-rate instrument is P.U.(A) 464/2025; the ICE values were not re-read: B). -/

namespace MyGlobal.Y2026.Vehicle
open TaxKernel TaxKernel.Global

def evSt : String := "Motor Vehicles (Registration and Licensing) Rules 1959 [L.N. 173/1959] Fourth Schedule Part I item 11(8)(b) (Part II item 11(7)(b), Sabah, the same table) as substituted by P.U.(A) 464/2025 (gazetted 29.12.2025, in force 1.1.2026), electric motor power in watts, per annum; research my.json entry 6 (reviewer RC1, 2026-11-23, A); builder X2"

def lkm26 : String := "; 2026: P.U.(A) 464/2025 amends only the electric-vehicle items of the Fourth Schedule; the cc schedule for petrol and diesel cars and motorcycles is not amended in 2025-26 (P.U.(A) list of lom.agc.gov.my screened, P.U.(A) 177/2024 the last change; research my.json entry 6, reviewer RC1, B; the ICE values were not re-read; builder X2)"

/-- RM a year by the electric motor's power in kW, counted in started ten-kilowatt steps (band from = the step's upper kW). -/
def evBands : List (Int × Int) := [(0, 20), (60, 30), (70, 40), (80, 50), (90, 60), (100, 70), (110, 80), (120, 100), (130, 120), (140, 140), (150, 160), (160, 180), (170, 200), (180, 220), (190, 240), (200, 260), (210, 280), (220, 305), (230, 335), (240, 365), (250, 395), (260, 425), (270, 455), (280, 485), (290, 515), (300, 545), (310, 575), (320, 615), (330, 665), (340, 715), (350, 765), (360, 815), (370, 865), (380, 915), (390, 965), (400, 1015), (410, 1065), (420, 1140), (430, 1240), (440, 1340), (450, 1440), (460, 1540), (470, 1640), (480, 1740), (490, 1840), (500, 1940), (510, 2040), (520, 2165), (530, 2315), (540, 2465), (550, 2615), (560, 2765), (570, 2915), (580, 3065), (590, 3215), (600, 3365), (610, 3515), (620, 3690), (630, 3890), (640, 4090), (650, 4290), (660, 4490), (670, 4690), (680, 4890), (690, 5090), (700, 5290), (710, 5490), (720, 5715), (730, 5965), (740, 6215), (750, 6465), (760, 6715), (770, 6965), (780, 7215), (790, 7465), (800, 7715), (810, 7965), (820, 8240), (830, 8540), (840, 8840), (850, 9140), (860, 9440), (870, 9740), (880, 10040), (890, 10340), (900, 10640), (910, 10940), (920, 11265), (930, 11615), (940, 11965), (950, 12315), (960, 12665), (970, 13015), (980, 13365), (990, 13715), (1000, 14065), (1010, 14415), (1020, 20000)]

-- provenance: statute (expected table parsed from law/pua_464_2025_rule-002_malaysia-law.md: P.U. (A) 464/2025 rule 2, the table substituted in the Fourth Schedule of L.N. 173/1959, Part I item 11(8)(b), Part II item 11(7)(b) and Part III, Global law repository lexifina/malaysia-law; parser the build tools)
/-- The 98 bands are the electric-motor fee table of P.U. (A) 464/2025 (in force 1.1.2026), from "50,000 or less" (RM 20) to
"1,010,001 or more" (RM 20,000); the parser also checks that the West Malaysia, Sabah and Sarawak tables are identical. -/
theorem evBands_matches_source : evBands = MyTableAnchorsEv.expectedEvBands := by decide

def evLkm : VehicleTax :=
  { name := "Lesen kenderaan motor (kenderaan elektrik)", kinds := [.car], fuels := [.electric],
    parts := [(.engineKw, { step := 10, bands := evBands })], statute := evSt }

def evTaxes : List VehicleTax := [evLkm]

def evCharges (g : CanonGlobal) : List Charge := vehicleTaxCharges evTaxes g (firstOnly := true)

/-- Vehicles the 2026 licence rules cannot compute or have no rule for: listed, never charged. -/
def notes26 (g : CanonGlobal) : List String :=
  vehicleTaxUnknown "LKM" (Consumption.myLkm g ++ evTaxes) g ++ vehicleTaxUnmatched "LKM" (Consumption.myLkm g ++ evTaxes) g
  ++ (if g.vehicles.isEmpty then [] else ["LKM 2026: petrol and diesel cars and motorcycles at the JPJ guideline's Peninsular Malaysia rates (Sabah, Sarawak, Langkawi, Pangkor differ), a car read as a saloon; electric cars by motor power (kW, whole kW) from 1.1.2026 (P.U.(A) 464/2025: the same table in West Malaysia and Sabah); hybrid and other fuels and other vehicle kinds not modelled"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evLkm.parts.map (fun (_, t) => t.amount 50) == [20]
#guard evLkm.parts.map (fun (_, t) => t.amount 51) == [30]
#guard evLkm.parts.map (fun (_, t) => t.amount 60) == [30]
#guard evLkm.parts.map (fun (_, t) => t.amount 61) == [40]
#guard evLkm.parts.map (fun (_, t) => t.amount 100) == [70]
#guard evLkm.parts.map (fun (_, t) => t.amount 120) == [100]
#guard evLkm.parts.map (fun (_, t) => t.amount 200) == [260]
#guard evLkm.parts.map (fun (_, t) => t.amount 300) == [545]
#guard evLkm.parts.map (fun (_, t) => t.amount 390) == [965]
#guard evLkm.parts.map (fun (_, t) => t.amount 500) == [1940]
#guard evLkm.parts.map (fun (_, t) => t.amount 600) == [3365]
#guard evLkm.parts.map (fun (_, t) => t.amount 1000) == [14065]
#guard evLkm.parts.map (fun (_, t) => t.amount 1010) == [14415]
#guard evLkm.parts.map (fun (_, t) => t.amount 1011) == [20000]
#guard evLkm.parts.map (fun (_, t) => t.amount 1500) == [20000]

end MyGlobal.Y2026.Vehicle
