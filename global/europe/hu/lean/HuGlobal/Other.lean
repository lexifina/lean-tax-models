import HuGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# HU 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes recorded by the registry (Helyi iparűzési adó (local business tax on adjusted turnover, up to 2 %); KATA/KIVA small-business regimes; windfall/sector surtaxes (2022-2025)): tried the registry's row (background, not a read text); not modelled; would unlock: the statutes named in the registry row

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: model (high revenue): helyi iparűzési adó up to 2 % of adjusted turnover (Budapest 2 %); KATA/KIVA optional regimes


## 5200 Gépjárműadó (pass 11, kernel 2.4.0, grade A)
Source: 1991. évi LXXXII. törvény a gépjárműadóról, net.jogtar.hu via the Internet Archive 2025-06-17 (`hu/law/gjt1991_wb2025.txt`); NAV, "Belföldi gépjárműadó 2025. évre valorizált adómértéke" (`hu/law/nav_gjt_valorizalt_2025.txt`).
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

/-! 2025 fix (builder 5, research c2025/hu.json entry 8): cégautóadó (Gjt. 17/A-17/G. §) on a company's passenger cars,
monthly by kW and környezetvédelmi osztály (17/E. § (1), 1. melléklet; 17/E (2) indexes only after 2025): columns 0-4,
6-10 and 5, 14-15. The input gives the Euro class, not the Hungarian class: Euro 0 read as 0-4, Euro 1-5 as 6-10,
Euro 6 and later as 14-15 (B); hybrids and zero-emission cars (class 5 / 5E, 19/D transitional rule) are grade C. Annual
amount = 12 x the monthly one, x months held / 12. The 17/F. § credit of the gépjárműadó paid on the same car is not
applied (upper bound). Heavy vehicles (7. § (2) per 100 kg of own mass + half the payload) stay grade C. -/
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
    ["5200 cégautóadó: környezetvédelmi osztály read from the Euro class (B); the 17/F. § credit of the gépjárműadó paid on the same car is not applied (upper bound); hybrids, zero-emission cars and cars used privately but expensed are grade C"]
    ++ (if !(vehicleTaxUnknown "Cégautóadó" vs g).isEmpty then ["5200 cégautóadó: a car lacks its kW or Euro class (grade C)"] else [])
  else []
/-- guards: the amount of the first tax of `ts` that computes vehicle `v` in year `y` (-1: none) -/
def amtIn (ts : List VehicleTax) (y : Nat) (v : Vehicle) : Int :=
  match ts.find? (·.computes y v) with
  | some t => t.amount y v
  | none => -1

/-! ## 6000 Helyi iparűzési adó (tab corprate, 1 Dec 2026)
1990. évi C. törvény a helyi adókról (Htv.) 39. § (1): the base is the net sales revenue less the cost of goods sold, the
value of mediated services, subcontracted work, material costs and direct R&D costs; 39. § (4): above HUF 500 million of
net sales, cost of goods sold and mediated services are deductible only up to 100 % of the first HUF 500 million, 85 % of
the part to HUF 20 billion, 75 % to HUF 80 billion and 70 % above (the cap is applied here to all the stated costs, so the
base is an upper bound where materials are large); 40. § (1): rate at most 2 %, set by the municipality (Budapest 2 %).
Sources: PwC Hungary, corporate other taxes; BKIK, local business tax (HIPA). Input `company.huLbtDeductibleCosts`
(the 39. § (1) costs); without it no amount is computed. -/
def lbtCostCap (sales : Int) : Int :=
  min sales 500000000 + max 0 (min sales 20000000000 - 500000000) * 85 / 100
    + max 0 (min sales 80000000000 - 20000000000) * 75 / 100 + max 0 (sales - 80000000000) * 70 / 100

def lbtBase (sales costs : Int) : Int := max 0 (sales - min (max 0 costs) (lbtCostCap sales))

def lbtCosts (g : CanonGlobal) : Int := TaxKernel.K.«huLbtDeductibleCosts».int (g.raw.getObjValD TaxKernel.K.«company».name) (-1)

def lbtF : Family :=
  { name := "6000 Helyi iparűzési adó", covers := [.other],
    run := fun _ g _ =>
      if g.entity != .company || lbtCosts g < 0 || g.company.turnover ≤ 0 then [] else
      let b := lbtBase g.company.turnover (lbtCosts g)
      [charge .other "Helyi iparűzési adó (Budapest, 2 %)" b id (fun v => v * 2 / 100) (event := "year") (level := .local)
        (statute := "Htv. (1990. évi C. tv.) 39. § (1), (4): net sales less cost of goods sold, mediated services, subcontracted work, material and direct R&D costs; 40. § (1): at most 2 %, Budapest 2 %")] }

def lbtNotes (g : CanonGlobal) : List String :=
  if g.entity != .company || g.company.turnover ≤ 0 then []
  else if lbtCosts g < 0 then
    ["6000 helyi iparűzési adó (Htv. 39-40. §) not computed: give company.huLbtDeductibleCosts (cost of goods sold, mediated services, subcontracted work, materials)"]
  else ["6000 helyi iparűzési adó at the Budapest rate (2 %, the Htv. 40. § maximum); innovációs járulék (2011. évi LXXVI. tv.) not computed: micro and small enterprises are exempt"]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Gépjárműadó (pass 11)", covers := [.useOfGoods],
     run := fun args g prev =>
       vehicleTaxCharges p11huVeh g (firstOnly := true) }, cegF cegVeh25, lbtF]

def absent : List Absent :=
  []

def notes : List String := ["HU 5200 Gépjárműadó pass 11: Gjt. via the Internet Archive 2025-06-17 (`hu/law/gjt1991_wb2025.txt`); 2025 rates as published by NAV under 7/A. § (`hu/law/nav_gjt_valorizalt_2025.txt`) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if true then ["6000 Other taxes recorded by the registry: not modelled (grade C: the registry's row (background, not a read text); not modelled)"] else [])
  ++ (if !(vehicleTaxUnknown "Gépjárműadó" p11huVeh g).isEmpty then ["5200 Gépjárműadó: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Gépjárműadó" p11huVeh g).isEmpty then ["5200 Gépjárműadó: a vehicle no rule reaches: motorcycles, buses, lorries (7. § (2) per 100 kg), trailers (grade C)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 gépjárműadó: the year of first registration is read as the year of manufacture (7. § (1) counts from the year of manufacture)"] else [])
  ++ (if g.vehicles.any (fun v => v.fuel == .pluginHybrid) then ["5200 gépjárműadó: a plug-in hybrid is taxed by kW; it is exempt only if classed környezetkímélő (KöHÉM 2. § (6)), which the input does not give"] else [])
  ++ cegNotes cegVeh25 g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 110, firstRegYear := 2019 } == 34100
#guard p11amt p11huVeh { kind := "car", fuel := .diesel, engineKw := 85, firstRegYear := 2022 } == 30600
#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := 2021 } == 31000
#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := 2017 } == 24000
#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := 2010 } == 19500
#guard p11amt p11huVeh { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := 2009 } == 14500
#guard p11amt p11huVeh { kind := "car", fuel := .electric, engineKw := 150, firstRegYear := 2024 } == 0
-- tab corprate: HUF 3.6 bn net sales, 1.98 bn deductible costs: base 1.62 bn; the 39. § (4) cap at 3.6 bn is 3.135 bn
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard lbtCostCap 3600000000 == 3135000000
#guard lbtBase 3600000000 1980000000 == 1620000000
#guard lbtBase 3600000000 3500000000 == 465000000
#guard lbtBase 400000000 100000000 == 300000000

-- 2025 fix guards (builder 5): cégautóadó 2025, 12 x the monthly amount
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .petrol, engineKw := 100, euroClass := 6, firstRegYear := 2020 } == 288000
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .diesel, engineKw := 60, euroClass := 4, firstRegYear := 2010 } == 288000
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .petrol, engineKw := 130, euroClass := 0, firstRegYear := 1990 } == 1164000
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .petrol, engineKw := 50, euroClass := 5, firstRegYear := 2012 } == 228000
#guard amtIn cegVeh25 2025 { kind := "car", fuel := .electric, engineKw := 100, euroClass := 6, firstRegYear := 2020 } == -1

end HuGlobal.Other
