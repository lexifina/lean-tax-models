import HuGlobal.Pit
import TaxKernel.Global2

/-!
# HU 2025: Other family not reached (incomplete)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes recorded by the registry (Helyi iparűzési adó (local business tax on adjusted turnover, up to 2 %); KATA/KIVA small-business regimes; windfall/sector surtaxes (2022-2025)): tried the registry's row (background, not a read text); not modelled; would unlock: the statutes named in the registry row

* **5200 triage**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed; national vs municipal frame to be recorded with the act

* **6000 triage**: model (high revenue): helyi iparűzési adó up to 2 % of adjusted turnover (Budapest 2 %); KATA/KIVA optional regimes


## 5200 Gépjárműadó (kernel 2.4.0)
Source: 1991. évi LXXXII. törvény a gépjárműadóról, net.jogtar.hu via copy of 2025-06-17; NAV, "Belföldi gépjárműadó 2025. évre valorizált adómértéke".
* 6. § (1): the base of a passenger vehicle is its registered power in kW (horsepower / 1,36 where only hp is registered)
* 7. § (1): per kW, by calendar years after the year of manufacture: in that year and the 3 following 345 Ft, 4th-7th 300, 8th-11th 230, 12th-15th 185, from the 16th 140 (the 2024 amounts)
* 7/A. §: after 2024 each rate is the previous year's rate indexed by the July CPI change and rounded; NAV publishes the rates by 31 October: for 2025, 360 / 310 / 240 / 195 / 145 Ft/kW
* 5. § g): the környezetkímélő gépkocsi is exempt (electric and hydrogen cars read as such)
-/

namespace HuGlobal.Other
open TaxKernel TaxKernel.Global

/-- guards: the amount of the first tax of `ts` that computes vehicle `v` in 2025 (-1: none computes it) -/
def p11amt (ts : List VehicleTax) (v : Vehicle) : Int :=
  match ts.find? (·.computes 2025 v) with
  | some t => t.amount 2025 v
  | none => -1

def p11huRow (lo hi r : Int) (st : String) : VehicleTax :=
  { name := "Gépjárműadó", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other],   «when» := [(.age, lo, hi)], parts := [(.engineKw, QtyTable.perUnit r 1)], statute := st }
def p11huVeh : List VehicleTax :=
  [{ name := "Gépjárműadó", kinds := ["car"], fuels := [.electric, .hydrogen],    statute := "Gjt. 5. § g): a környezetkímélő gépkocsi (KöHÉM 2. § (6): purely electric and other zero-emission cars) is exempt" },  p11huRow (-1) 3 360 "Gjt. 6. § (1), 7. § (1), 7/A. §: year of manufacture and the 3 following calendar years, 360 Ft/kW (2025, NAV)",  p11huRow 3 7 310 "Gjt. 6. § (1), 7. § (1), 7/A. §: 4th-7th calendar year after the year of manufacture, 310 Ft/kW (2025, NAV)",  p11huRow 7 11 240 "Gjt. 6. § (1), 7. § (1), 7/A. §: 8th-11th calendar year, 240 Ft/kW (2025, NAV)",  p11huRow 11 15 195 "Gjt. 6. § (1), 7. § (1), 7/A. §: 12th-15th calendar year, 195 Ft/kW (2025, NAV)",  p11huRow 15 VehicleTax.noBound 145 "Gjt. 6. § (1), 7. § (1), 7/A. §: 16th calendar year and later, 145 Ft/kW (2025, NAV)"]

/-! 2025 fix (research entry 8): cégautóadó (Gjt. 17/A-17/G. §) on a company's passenger cars,
monthly by kW and környezetvédelmi osztály (17/E. § (1), 1. melléklet; 17/E (2) indexes only after 2025): columns 0-4,
6-10 and 5, 14-15. The input gives the Euro class, not the Hungarian class: Euro 0 read as 0-4, Euro 1-5 as 6-10,
Euro 6 and later as 14-15 (B); hybrids and zero-emission cars (class 5 / 5E, 19/D transitional rule) are incomplete. Annual
amount = 12 x the monthly one, x months held / 12. The 17/F. § credit of the gépjárműadó paid on the same car is not
applied (upper bound). Heavy vehicles (7. § (2) per 100 kg of own mass + half the payload) stay incomplete. -/
def cegRow (lo hi elo ehi m : Int) (st : String) : VehicleTax :=
  { name := "Cégautóadó", kinds := ["car"], fuels := [.petrol, .diesel, .lpg, .cng, .other],
    «when» := [(.engineKw, lo, hi), (.euroClass, elo, ehi)], fixed := 12 * m, statute := st ++ s!": {m} Ft per month" }
def cegKw : List (Int × Int × String) := [(-1, 50, "0-50 kW"), (50, 90, "51-90 kW"), (90, 120, "91-120 kW"), (120, VehicleTax.noBound, "120 kW felett")]
def cegCols : List (Int × Int × String) := [(-1, 0, "osztály 0-4 (Euro 0)"), (0, 5, "osztály 6-10 (Euro 1-5)"), (5, VehicleTax.noBound, "osztály 5, 14-15 (Euro 6)")]
def cegVeh (tab : List (List Int)) (src : String) : List VehicleTax :=
  (cegKw.zip tab).flatMap fun ((lo, hi, kl), row) => (cegCols.zip row).map fun ((elo, ehi, cl), m) => cegRow lo hi elo ehi m (src ++ ", " ++ kl ++ ", " ++ cl)
def cegVeh25 : List VehicleTax :=
  cegVeh [[37000, 19000, 17000], [49000, 24000, 19000], [73000, 49000, 24000], [97000, 73000, 49000]] "Gjt. 17/E. § (1), 1. melléklet (2025)"
def cegF (vs : List VehicleTax) : Family :=
  { name := "5200 Cégautóadó", covers := [.useOfGoods],
    run := fun _ g _ => if g.entity == .company then vehicleTaxCharges vs g (firstOnly := true) else [] }
def cegNotes (vs : List VehicleTax) (g : CanonGlobal) : List String :=
  if g.entity == .company && !g.vehicles.isEmpty then
    ["5200 cégautóadó: környezetvédelmi osztály read from the Euro class (B); the 17/F. § credit of the gépjárműadó paid on the same car is not applied (upper bound); hybrids, zero-emission cars and cars used privately but expensed are incomplete"]
    ++ (if !(vehicleTaxUnknown "Cégautóadó" vs g).isEmpty then ["5200 cégautóadó: a car lacks its kW or Euro class (incomplete)"] else [])
  else []
/-- guards: the amount of the first tax of `ts` that computes vehicle `v` in year `y` (-1: none) -/
def amtIn (ts : List VehicleTax) (y : Nat) (v : Vehicle) : Int :=
  match ts.find? (·.computes y v) with
  | some t => t.amount y v
  | none => -1

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Gépjárműadó (11)", covers := [.useOfGoods],
     run := fun args g prev =>
       vehicleTaxCharges p11huVeh g (firstOnly := true) }, cegF cegVeh25]

def absent : List Absent :=
  []

def notes : List String := ["HU 5200 Gépjárműadó Gjt. via copy of 2025-06-17; 2025 rates as published by NAV under 7/A. §"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if true then ["6000 Other taxes recorded by the registry: not modelled (incomplete: the registry's row (background, not a read text); not modelled)"] else [])
  ++ (if !(vehicleTaxUnknown "Gépjárműadó" p11huVeh g).isEmpty then ["5200 Gépjárműadó: a vehicle lacks an attribute the rate needs (incomplete)"] else [])
  ++ (if !(vehicleTaxUnmatched "Gépjárműadó" p11huVeh g).isEmpty then ["5200 Gépjárműadó: a vehicle no rule reaches: motorcycles, buses, lorries (7. § (2) per 100 kg), trailers (incomplete)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 gépjárműadó: the year of first registration is read as the year of manufacture (7. § (1) counts from the year of manufacture)"] else [])
  ++ (if g.vehicles.any (fun v => v.fuel == .pluginHybrid) then ["5200 gépjárműadó: a plug-in hybrid is taxed by kW; it is exempt only if classed környezetkímélő (KöHÉM 2. § (6)), which the input does not give"] else [])
  ++ cegNotes cegVeh25 g

#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 110, firstRegYear := 2019 } == 34100
#guard p11amt p11huVeh { kind := "car", fuel := .diesel, engineKw := 85, firstRegYear := 2022 } == 30600
#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := 2021 } == 31000
#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := 2017 } == 24000
#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := 2010 } == 19500
#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := 2009 } == 14500
#guard p11amt p11huVeh { kind := "car", fuel := .electric, engineKw := 150, firstRegYear := 2024 } == 0

-- 2025 fix guards: cégautóadó 2025, 12 x the monthly amount
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .petrol, engineKw := 100, euroClass := 6, firstRegYear := 2020 } == 288000
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .diesel, engineKw := 60, euroClass := 4, firstRegYear := 2010 } == 288000
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .petrol, engineKw := 130, euroClass := 0, firstRegYear := 1990 } == 1164000
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .petrol, engineKw := 50, euroClass := 5, firstRegYear := 2012 } == 228000
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .electric, engineKw := 100, euroClass := 6, firstRegYear := 2020 } == -1

end HuGlobal.Other
