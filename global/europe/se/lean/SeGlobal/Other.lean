import SeGlobal.Pit
import SeGlobal.WeightTax
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# SE 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes


## 5200 Fordonsskatt (pass 10, kernel 2.4.0, grade A)
Source: Vägtrafikskattelag (2006:227), Riksdagen (`se/law/vtsl2006_227.txt`).
* 8 §: grundbelopp 360 kronor a year; 9 §: koldioxidbelopp 22 kronor per g CO2/km above 111 g (11 kronor for alcohol and gas other than LPG)
* 9 a §: cars of fordonsår 2018 or later first taxable from 1 June 2022, for the first three years: 107 kronor per g above 75 up to 125 g and 132 kronor per g above 125 g (not for gas cars)
* 7 §, 10 §: diesel cars: (grundbelopp + koldioxidbelopp) x bränslefaktor 2,37 + miljötillägg 250 kronor (500 if first taxable before the end of 2007); diesel of fordonsår 2018 first taxable from 1 July 2018: + bränsletillägg 13,52 kronor per g CO2/km + miljötillägg
* the first three years are read by calendar year: cars first registered 2023-2025 are inside them for all of 2025; the text is the consolidation to SFS 2025:1369 (amendments to bilaga 2 only after Lag 2024:1134)


## year-in-force re-cite (pass 12, FT reviewer 6 Y-12)
* vägtrafikskattelag 2 kap. 9 a § as worded by Lag 2024:1134 applies from 1 February 2025; January 2025 falls under the old first and third paragraphs (one month of the year; not split)


## 5200 2 kap. 9 a §: the three-year window (pass 17, kernel 2.7.0)
* 9 a § (Lag 2024:1134): for cars of fordonsår 2018 or later first taxable on 1 June 2022 or later, the 107 / 132 kronor koldioxidbelopp applies instead of 9 § "under tid som infaller under de tre första åren" from first taxability
* Kernel: the ordinary 9 § part (22 kronor per g above 111) plus a window part with the difference (107 kronor per g from 75, 85 from 111, 110 from 125: 107 - 22 and 132 - 22 above 111), `partWindows := [{ part := 1, months := 36 }]`; cars first registered January-May 2022 are outside 9 a §; a 2022 car without the month is grade C
* Hand check (case se-veh-2022-08): petrol, 140 g/km, first registered August 2022: window August 2022-July 2025, 7 months of 2025: 360 + 22 x 29 + (36 x 107 + 14 x 85 + 15 x 110) x 7/12 = 360 + 638 + 6 692 x 7/12 = 4 901,67 kronor (= 360 + 638 x 5/12 + 7 330 x 7/12)

* **6000 not levied (cited, gap pass, grade B)**: European Commission TEDB, SE: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 499, 503, 516, 705, 890, 501, 512, 513, 517, 527-530, 708, 886, 3907, 5022, 5422, 5599, 5700, 5800, 5801) read against the OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 85 (6000: taxes on bases other than those of headings 1000-5000): none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: capital income tax and dividend withholding 1100; tax on life insurance premiums and on pension fund earnings 1100 / 1200; real estate tax and fee 4100; stamp duty 4400; payroll tax (särskild löneskatt) 3000 / 2200 (§ 47); sulphur, gravel, pesticide, nuclear, waste, chemicals, nicotine, plastic-bag and incineration taxes 5121 / 5128; motor vehicle tax 5200; lottery, gambling and air travel taxes 5126 (§ 72); traffic insurance tax 5126; bank deposit guarantee fee 5126 (§ 73) (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))


## 6000 Kyrkoavgift (Svenska kyrkan): not a tax (OECD guide § 6) (gap pass, grade C)
Source: Lag (1998:1591) om Svenska kyrkan 1 § (the Church of Sweden is an Evangelical Lutheran faith community); lag (1999:291) om avgift till registrerat trossamfund 1 § (state help in fixing, debiting and collecting the fees; kyrkoavgift under 7-8 §§ of the 1998 act), lexifina/sweden-law `1998/1591/1.md`, `1999/291/1.md` (HEAD 2026-11-16, wording since Lag 2024:490).
* OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 6: church taxes are included only in countries where the church forms part of general government; levies paid to non-government bodies are excluded even where compulsory, unless the government is more than an agent
* not a tax (OECD guide § 6): since 2000 the Church of Sweden is a registered faith community, not a state body; the Skatteverket only helps to fix, debit and collect the fee (agency capacity); the 1.x model does not charge it

* **6000: absence withdrawn (gap pass 2)**: gap pass 2: the cited absence of the gap pass (TEDB list read against the guide) is withdrawn: OECD Revenue Statistics detailed table (sdmx.oecd.org, OECD.CTP.TPS DSD_REV_OECD@DF_REVSWE v2.0, fetched 2026-11-22 with a plain research user-agent, copy `tools/in_gap2/oecd/SWE.csv`, SHA256SUMS; general government S13; 2025 not yet published) books revenue under heading 6000: 6200 total 2 617, 3 294, 2 057, 2 465 million SEK in 2021-2024 (unnamed); the national taxes behind it not read
-/

namespace SeGlobal.Other
open TaxKernel TaxKernel.Global

/-- Vägtrafikskattelag (2006:227) 2 kap. 8-10 §§ (öre a year; multiplierBp 100 gives kronor) -/
def p10seCar (fs : List VehicleFuel) (f t : Nat) (fixed : Int) (co2 : QtyTable) (st : String) : VehicleTax :=
  { name := "Fordonsskatt", kinds := ["car"], fuels := fs, regFrom := f, regTo := t, fixed := fixed,   parts := [(.co2GKm, co2)], multiplierBp := 100, statute := st }
def p10seNonDiesel : List VehicleFuel := [.petrol, .hybrid, .pluginHybrid, .electric, .lpg, .hydrogen, .other]
def p10seVeh : List VehicleTax :=
  [p10seCar [.cng] 2006 0 36000 { steps := [(111, 1100)] } "2 kap. 7-9 §§: grundbelopp 360 kr, 11 kr per g CO2/km above 111 (gas other than LPG)",  p10seCar p10seNonDiesel 2023 0 36000 { steps := [(75, 10700), (125, 13200)] } "2 kap. 7, 8, 9 a §§: first three years: 360 kr, 107 kr per g above 75 to 125, 132 kr per g above 125",  p10seCar [.diesel] 2023 0 61000 { steps := [(0, 1352), (75, 12052), (125, 14552)] } "2 kap. 7, 8, 9 a, 10 §§: first three years, diesel: 360 kr + 107 / 132 kr per g + bränsletillägg 13,52 kr per g + miljötillägg 250 kr",  p10seCar p10seNonDiesel 2006 2022 36000 { steps := [(111, 2200)] } "2 kap. 7-9 §§: grundbelopp 360 kr, 22 kr per g CO2/km above 111",  p10seCar [.diesel] 2018 2022 61000 { steps := [(0, 1352), (111, 3552)] } "2 kap. 7 § tredje stycket, 8-10 §§: diesel of fordonsår 2018 or later: 360 kr + 22 kr per g above 111 + bränsletillägg 13,52 kr per g + miljötillägg 250 kr",  p10seCar [.diesel] 2008 2017 110320 { steps := [(111, 5214)] } "2 kap. 7 § andra stycket, 8-10 §§: diesel: (360 kr + 22 kr per g above 111) x bränslefaktor 2,37 + miljötillägg 250 kr",  p10seCar [.diesel] 2006 2007 135320 { steps := [(111, 5214)] } "2 kap. 7 § andra stycket, 8-10 §§: diesel: (360 kr + 22 kr per g above 111) x 2,37 + miljötillägg 500 kr (taxable before the end of 2007)"]
/-- p17 (kernel 2.7.0): 2 kap. 9 a § as a window part: the 107 / 132 kronor amounts less the 9 § 22 kronor above 111 g, for the
months of the first three years after the car became taxable (`partWindows`, 36 months from the month of first registration) -/
def p17seWinDiff : QtyTable := { steps := [(75, 10700), (111, 8500), (125, 11000)] }
def p17seCarW (fs : List VehicleFuel) (f t : Nat) (w : List (VehicleAttr × Int × Int)) (fixed : Int) (co2 : QtyTable) (st : String) : VehicleTax :=
  { p10seCar fs f t fixed co2 st with when := w, parts := [(.co2GKm, co2), (.co2GKm, p17seWinDiff)], partWindows := [{ part := 1, months := 36 }] }
def p17seOrd : QtyTable := { steps := [(111, 2200)] }
def p17seDsl : QtyTable := { steps := [(0, 1352), (111, 3552)] }
/-- 9 a § reaches cars of fordonsår 2018 or later first taxable from 1 June 2022 (not gas other than LPG): first registered
2023-2025, or 2022 from June (`firstRegMonth` 6-12); a 2022 car without the month is not placed (grade C) -/
def p17seVeh : List VehicleTax :=
  [ p10seVeh[0]!,   p17seCarW p10seNonDiesel 2023 0 [] 36000 p17seOrd "2 kap. 7-9, 9 a §§: 360 kr + 22 kr per g above 111; first three years: 107 kr per g above 75 to 125 and 132 kr above 125 instead (window part)",   p17seCarW [.diesel] 2023 0 [] 61000 p17seDsl "2 kap. 7, 8, 9, 9 a, 10 §§: diesel: 360 kr + 22 kr per g above 111 + bränsletillägg 13,52 kr per g + miljötillägg 250 kr; first three years 107 / 132 kr per g instead of 22 (window part)",   p17seCarW p10seNonDiesel 2022 2022 [(.firstRegMonth, 5, 12)] 36000 p17seOrd "2 kap. 7-9, 9 a §§ (first taxable June-December 2022): 360 kr + 22 kr per g above 111; 107 / 132 kr per g instead to the end of the three years (window part)",   p17seCarW [.diesel] 2022 2022 [(.firstRegMonth, 5, 12)] 61000 p17seDsl "2 kap. 7-10 §§, 9 a § (diesel first taxable June-December 2022): 360 kr + 22 kr per g above 111 + 13,52 kr per g + 250 kr; 107 / 132 kr per g instead to the end of the three years (window part)",   p10seCar p10seNonDiesel 2006 2021 36000 p17seOrd "2 kap. 7-9 §§: grundbelopp 360 kr, 22 kr per g CO2/km above 111",   { p10seCar p10seNonDiesel 2022 2022 36000 p17seOrd "2 kap. 7-9 §§ (first taxable January-May 2022, outside 9 a §): 360 kr, 22 kr per g CO2/km above 111" with when := [(.firstRegMonth, 0, 5)] },   p10seCar [.diesel] 2018 2021 61000 p17seDsl "2 kap. 7 § tredje stycket, 8-10 §§: diesel of fordonsår 2018 or later: 360 kr + 22 kr per g above 111 + bränsletillägg 13,52 kr per g + miljötillägg 250 kr",   { p10seCar [.diesel] 2022 2022 61000 p17seDsl "2 kap. 7 § tredje stycket, 8-10 §§ (diesel first taxable January-May 2022, outside 9 a §): 360 kr + 22 kr per g above 111 + 13,52 kr per g + 250 kr" with when := [(.firstRegMonth, 0, 5)] },   p10seVeh[5]!, p10seVeh[6]! ]

def pOt9seVeh : List VehicleTax := SeGlobal.WeightTax.rules ++ p17seVeh

-- National Sweden, both 2025 and 2026. VTSL 1 kap. 5 § defines fordonsår;
-- VTSL 2 kap. 2 §: "trettio år eller äldre", "som inte används i yrkesmässig trafik"
-- including taxi traffic. Lag (2006:228) 4 § carries this exemption into the weight tax.
-- Official 2012 wording and current 2026 wording: owners/SE/sources/VEHICLE_STATUS.md.
def statutoryVehicleYear (v : Vehicle) (j : Lean.Json) : Nat :=
  let modelYear := (j.getObjValAs? Nat "modelYear").toOption.getD 0
  let manufactureYear := (j.getObjValAs? Nat "manufactureYear").toOption.getD 0
  let firstUseYear := (j.getObjValAs? Nat "firstUseYear").toOption.getD 0
  if 0 < modelYear then modelYear else if 0 < manufactureYear then manufactureYear
  else if 0 < firstUseYear then firstUseYear else v.firstRegYear

def veteranAge (g : CanonGlobal) (v : Vehicle) (j : Lean.Json) : Bool :=
  let y := statutoryVehicleYear v j
  (g.year == 2025 || g.year == 2026) && v.kind == "car" && 0 < y && y + 30 ≤ g.year

def professionalTraffic (j : Lean.Json) : Option Bool :=
  (j.getObjValAs? Bool "seProfessionalTraffic").toOption

-- No exemption is inferred from an omitted use fact. Unknown qualification is listed.
def ordinaryVehicleTax (g : CanonGlobal) (v : Vehicle) (j : Lean.Json) : Bool :=
  !veteranAge g v j || professionalTraffic j == some true

-- VTSL 2 kap. 7 § and the incorporated annex to Lag (2001:1080):
-- older El/Hybrid/2005 cars use the CO2 branch; the vehicle year governs the split.
def co2Category (v : Vehicle) (j : Lean.Json) : Option Bool :=
  let y := statutoryVehicleYear v j
  if v.kind != "car" || y == 0 then none else if 2006 ≤ y then some true else
  if [.electric, .hybrid, .pluginHybrid].contains v.fuel then some true else
  match (TaxKernel.K.«seEnvironmentalClass».str j).toLower with
  | "2005" | "2005 pm" | "el" | "hybrid" => some true
  | "2000" => some false
  | "" => if 0 ≤ v.euroClass && v.euroClass ≤ 3 then some false else none
  | _ => none

def gasCapability (v : Vehicle) (j : Lean.Json) : Bool :=
  v.fuel == .cng || v.fuel == .hydrogen || TaxKernel.K.«seGasOtherThanLpg».bool j false

-- Older hybrid routing needs its actual combustion fuel, not the generic hybrid label.
def routingVehicle (v : Vehicle) (j : Lean.Json) : Option Vehicle :=
  if statutoryVehicleYear v j < 2006 && [.other, .unknown].contains v.fuel then none else
  if v.fuel == .hybrid || v.fuel == .pluginHybrid then
    match (TaxKernel.K.«seCombustionFuel».str j).toLower with
    | "diesel" => some { v with fuel := .diesel }
    | "petrol" => some { v with fuel := .petrol }
    | "cng" => some { v with fuel := .cng }
    | "lpg" => some { v with fuel := .lpg }
    | "" => if statutoryVehicleYear v j < 2006 || TaxKernel.K.«seGasOtherThanLpg».bool j false
      then none else some v -- retain the existing modern non-diesel convention
    | _ => none
  else some v

-- Existing cent-denominated rates, with the statutory reduced CO2 component where applicable.
def ordinaryCo2Rules (gas : Bool) : List VehicleTax :=
  let c := if gas then 1100 else 2200
  let d := if gas then 2607 else 5214
  [p10seCar (p10seNonDiesel ++ [.cng]) 1 0 36000 { steps := [(111, c)] }
      "VTSL 2 kap. 7-9 §§: ordinary CO2 branch, 360 kr plus 22 kr/g above 111; 11 kr/g for gas other than LPG",
   p10seCar [.diesel] 1 2007 135320 { steps := [(111, d)] }
      "VTSL 2 kap. 7, 9, 10 §§: ordinary CO2 component times 2.37, plus 500 kr before 2008",
   p10seCar [.diesel] 2008 0 110320 { steps := [(111, d)] }
      "VTSL 2 kap. 7, 9, 10 §§: ordinary CO2 component times 2.37, plus 250 kr from 2008"]

def modernCo2Rules (gas : Bool) : List VehicleTax :=
  let modernDiesel := p10seCar [.diesel] 2019 0 61000
    { steps := [(0, 1352), (111, 2452)] }
    "VTSL 2 kap. 7-10 §§: diesel and gas other than LPG, 360 kr + 11 kr/g above 111 + 13.52 kr/g + 250 kr; new tax decision from 2025-02-01"
  let first2018 := if gas then { modernDiesel with regFrom := 2018, regTo := 2018 }
    else p10seCar [.diesel] 2018 2018 61000 p17seDsl
      "VTSL 2 kap. 7, 8-10 §§: 2018-or-later vehicle year, first taxable from July 2018, diesel fuel addition"
  let oldDiesel := (ordinaryCo2Rules gas)[2]!
  let early2018 := { oldDiesel with regFrom := 2018, regTo := 2018, «when» := [(.firstRegMonth, 0, 6)] }
  let late2018 := { first2018 with when := [(.firstRegMonth, 6, 12)] }
  if gas then
    ((ordinaryCo2Rules true).map fun t =>
      if t.fuels == [.diesel] && t.regFrom == 2008 then { t with regTo := 2017 } else t)
      ++ [early2018, late2018, modernDiesel]
  else
    (p17seVeh.map fun t => if t.fuels == [.diesel] && t.regFrom == 2018 && t.regTo == 2021
      then { t with regFrom := 2019 } else t) ++ [early2018, late2018]

def currentDecision (j : Lean.Json) : Bool :=
  match isoYmd? (TaxKernel.K.«seTaxDecisionDate».str j) with
  | some (y, m, d) => 20250201 ≤ dayOrd y m d
  | none => false

def vehicleProfile (v : Vehicle) (j : Lean.Json) : Option (Vehicle × List VehicleTax) := do
  let category ← co2Category v j
  if !category then
    let w := { v with firstRegYear := statutoryVehicleYear v j }
    let ts := if TaxKernel.K.«seEnvironmentalClass».str j == "2000" then
      SeGlobal.WeightTax.rules.map fun t => { t with when := [(.massKg, 0, 3000)] }
      else SeGlobal.WeightTax.rules
    return (w, ts)
  let r ← routingVehicle v j
  let gas := gasCapability r j
  let modern := 2018 ≤ statutoryVehicleYear v j
  let newDiesel := r.fuel == .diesel && modern &&
    (2018 < r.firstRegYear || (r.firstRegYear == 2018 && 7 ≤ r.firstRegMonth))
  if gas && newDiesel && !currentDecision j then none else
    return (r, if modern then modernCo2Rules gas
      else if 2006 ≤ statutoryVehicleYear v j && statutoryVehicleYear v j == v.firstRegYear && !gas
        then p17seVeh else ordinaryCo2Rules gas)

def annualNonLiable (g : CanonGlobal) (v : Vehicle) (j : Lean.Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && v.kind == "car" &&
    (TaxKernel.K.«seOffRoadAllYear».bool j false || TaxKernel.K.«seTemporaryRegistrationAllYear».bool j false)

-- National Sweden, both 2025/2026: VTSL 2 kap. 11 §, 5 kap. 2 § and bilaga 1;
-- Lag (2006:228) 2 § incorporates the reduction for weight-taxed class-I cars.
-- "överstiger 384 kronor"; source/version/hash: owners/SE/sources/VEHICLE_MUNICIPALITY.md.
-- This per-vehicle fact is the taxpayer's traffic-register municipality at EVERY
-- applicable 5:2 payment-trigger time for this annual assessment, not home residence.
def taxpayerRegisterMunicipality (j : Lean.Json) : String :=
  ((((TaxKernel.K.«seTaxpayerRegisterMunicipality».str j).replace "Å" "å").replace "Ä" "ä").replace "Ö" "ö").toLower

def annexMunicipalities : List String :=
  ["arjeplog", "arvidsjaur", "gällivare", "haparanda", "jokkmokk", "kalix", "kiruna", "pajala", "älvsbyn", "överkalix", "övertorneå", "bjurholm", "dorotea", "lycksele", "malå", "norsjö", "sorsele", "storuman", "vilhelmina", "vindeln", "vännäs", "åsele", "berg", "bräcke", "härjedalen", "krokom", "ragunda", "strömsund", "åre", "sollefteå", "ånge", "ljusdal", "malung-sälen", "vansbro", "älvdalen", "torsby"]

def listedRegisterMunicipality (j : Lean.Json) : Bool :=
  annexMunicipalities.contains (taxpayerRegisterMunicipality j)

-- Part-year assessments and changes of register address need their payment events.
def fullAnnualMunicipalityScope (g : CanonGlobal) (v : Vehicle) : Bool :=
  (g.year == 2025 || g.year == 2026) && v.kind == "car" && v.months == 12 &&
  0 < v.firstRegYear && v.firstRegYear < g.year &&
  (v.heldFrom == "" || v.heldFrom == s!"{g.year}-01-01") &&
  (v.heldTo == "" || v.heldTo == s!"{g.year}-12-31")

def municipalityCharge (g : CanonGlobal) (v : Vehicle) (j : Lean.Json) (c : Charge) : Charge :=
  if !listedRegisterMunicipality j || !fullAnnualMunicipalityScope g v then c else
  let afterReduction := max 0 (c.due - 384)
  -- VTSL 8 kap. 1 §: "skattebelopp under 50 kronor, bortfaller beloppet".
  let payable := if afterReduction < 50 then 0 else afterReduction
  { c with
    credit := c.gross - payable
    due := payable
    statute := c.statute ++ "; VTSL 2 kap. 11 §, 5 kap. 2 §, bilaga 1; lag (2006:228) 2 §: annual 384 SEK reduction, taxpayer traffic-register municipality " ++
      TaxKernel.K.«seTaxpayerRegisterMunicipality».str j ++ "; VTSL 8 kap. 1 §: payable amount below 50 SEK lapses" }

def municipalityApplied (g : CanonGlobal) : Bool :=
  (vehicleRecords g).any fun (v, j, _) =>
    listedRegisterMunicipality j && fullAnnualMunicipalityScope g v &&
      !annualNonLiable g v j && ordinaryVehicleTax g v j

def municipalityNotes (g : CanonGlobal) : List String :=
  (vehicleRecords g).flatMap fun (v, j, label) =>
    if listedRegisterMunicipality j && !fullAnnualMunicipalityScope g v then
      [s!"5200 Fordonsskatt: {label} has a listed taxpayer-register municipality; the annual reduction requires a full-year assessment. Part-year/new-registration/payment-event treatment is not computed here"]
    else []

def vehicleCharges (g : CanonGlobal) : List Charge :=
  (vehicleRecords g).zipIdx.flatMap fun ((v, j, _), k) =>
    if annualNonLiable g v j then
      [charge .useOfGoods "Fordonsskatt" 0 (fun _ => 0) (fun _ => 0)
        (event := s!"vehicle {k + 1} ({v.source})")
        (statute := "VTSL 2 kap. 1 §; lag (2006:228) 3 §: declared off-road or only temporary registration throughout the tax year")]
    else if ordinaryVehicleTax g v j then
      match vehicleProfile v j with
      | some (r, ts) => ((ts.filter (·.computesIn g r)).take 1).map fun t =>
          municipalityCharge g v j (t.toChargeIn g r k)
      | none => []
    else if professionalTraffic j == some false then
      [charge .useOfGoods "Fordonsskatt" 0 (fun _ => 0) (fun _ => 0)
        (event := s!"vehicle {k + 1} ({v.source})")
        (statute := "Vägtrafikskattelag (2006:227) 1 kap. 5 §, 2 kap. 2 § första stycket 2; lag (2006:228) 4 §: vehicle age at least 30, declared outside professional and taxi traffic")]
    else []

def vehicleRoutingNotes (g : CanonGlobal) : List String :=
  (vehicleRecords g).flatMap fun (v, j, label) =>
    if annualNonLiable g v j || !ordinaryVehicleTax g v j then [] else
    (if (co2Category v j).isNone then
      [s!"5200 Fordonsskatt: {label} needs a statutory vehicle year and environmental class for CO2/weight classification; Euro class alone above 3 is not classified"] else [])
    ++ (if (routingVehicle v j).isNone then
      [s!"5200 Fordonsskatt: {label} needs a known fuel and, for the older or alternative-fuel hybrid profile, seCombustionFuel (petrol/diesel/cng/lpg)"] else [])
    ++ (match routingVehicle v j with
      | some r => if gasCapability r j && r.fuel == .diesel && 2018 ≤ statutoryVehicleYear v j &&
          (2018 < r.firstRegYear || (r.firstRegYear == 2018 && 7 ≤ r.firstRegMonth)) && !currentDecision j then
        [s!"5200 Fordonsskatt: {label} needs seTaxDecisionDate on or after 2025-02-01 for the authority's diesel/alternative-gas profile; earlier-decision treatment is not computed"] else []
      | none => [])
    ++ (match vehicleProfile v j with
      | some (r, ts) => if !(ts.any (·.computesIn g r)) then
        [s!"5200 Fordonsskatt: {label} selected vehicle profile lacks a required amount/date attribute or fuel category (grade C)"] else []
      | none => [])

def vehicleStatusNotes (g : CanonGlobal) : List String :=
  vehicleRoutingNotes g ++ municipalityNotes g ++
  (vehicleRecords g).flatMap fun (v, j, label) =>
    if !annualNonLiable g v j && veteranAge g v j then
      (if (professionalTraffic j).isNone then
        [s!"5200 Fordonsskatt: {label} has veteran age; seProfessionalTraffic (including taxi traffic) is missing, so liability is not computed (grade C)"] else [])
      ++ (if (j.getObjValAs? Nat "modelYear").toOption.isNone && (j.getObjValAs? Nat "manufactureYear").toOption.isNone
          && (j.getObjValAs? Nat "firstUseYear").toOption.isNone then
        [s!"5200 Fordonsskatt: {label} firstRegYear is used as a proxy for first use because modelYear, manufactureYear and firstUseYear are absent; VTSL 1 kap. 5 § requires the register's vehicle year"] else [])
    else []

-- The generated 2026 plan reuses this family but has separate diagnostics.
-- Wrap its diagnostics at the hand-authored entry point; generated sources stay intact.
def withVehicleStatus (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun a g =>
      (m.unsupported a g).filter (fun n => !(municipalityApplied g &&
        n.startsWith "5200 fordonsskatt: the reduction of 2 kap. 11 §")) ++
      (if g.year == 2026 then vehicleStatusNotes g else []) }

def datedVehicleStatus (d : DatedModel) : DatedModel :=
  { d with base := withVehicleStatus d.base, years := d.years.map withVehicleStatus }

def vehicleHasUnknown (g : CanonGlobal) : Bool :=
  (vehicleRecords g).any fun (v, j, _) =>
    if annualNonLiable g v j || !ordinaryVehicleTax g v j then false else
    match vehicleProfile v j with
    | some (r, ts) => !(ts.any (·.computesIn g r)) && ts.any (·.selects g.year r)
    | none => false

def vehicleHasUnmatched (g : CanonGlobal) : Bool :=
  (vehicleRecords g).any fun (v, j, _) =>
    if annualNonLiable g v j || !ordinaryVehicleTax g v j then false else
    match vehicleProfile v j with
    | some (r, ts) => !(ts.any (·.selects g.year r))
    | none => false

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Fordonsskatt (pass 10; 9 a § window, pass 17)", covers := [.useOfGoods],
     run := fun args g prev =>
       vehicleCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["SE 5200 Fordonsskatt pass 10: data.riksdagen.se, ändrad t.o.m. SFS 2025:1369; 9 a § as worded by Lag (2024:1134) (`se/law/vtsl2006_227.txt`) (grade A)", "SE year-in-force re-cite (pass 12): vägtrafikskattelag 2 kap. 9 a § as worded by Lag 2024:1134 applies from 1 February 2025; January 2025 falls under the old first and third paragraphs (one month ", "SE 5200 pass 17 (kernel 2.7.0): 2 kap. 9 a § as a window part (partWindows, 36 months): a car first taxable from June 2022 pays the 107 / 132 kronor amounts only for the months of 2025 inside its first three years", "SE gap pass: Kyrkoavgift (Svenska kyrkan)", "SE 6000 gap pass 2: cited absence withdrawn (OECD Revenue Statistics book revenue under 6000)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  vehicleStatusNotes g ++
  (if vehicleHasUnknown g then ["5200 Fordonsskatt: a vehicle lacks an attribute the rate needs, or (first registered in 2022) the month that places it in or out of 9 a § and ends its window (grade C)"] else [])
  ++ (if vehicleHasUnmatched g then ["5200 Fordonsskatt: a vehicle no rule reaches: older cars outside the defined weight table, light buses and lorries, motorcycles (180 kr), heavy vehicles (bilaga 2) (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.fuel == .hybrid || v.fuel == .pluginHybrid) then ["5200 fordonsskatt: a hybrid is taken as not driven by diesel"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 fordonsskatt: the reduction of 2 kap. 11 § (cars at home in a municipality of bilaga 1) is not applied"] else [])
  ++ (if g.vehicles.any (fun v => 2022 ≤ v.firstRegYear) then ["5200 fordonsskatt 9 a §: the three years are counted as 36 whole months from the month of first registration (the last part-month is not counted); January 2025 is taken under the wording of Lag 2024:1134 (in force 1.2.2025)"] else [])
  ++ (if true then ["6000 Other taxes (6000): not modelled (grade C: gap pass 2, OECD Revenue Statistics book revenue under 6000)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (p10seVeh[1]!).amount 2025 { kind := "car", co2GKm := 120, fuel := .petrol, firstRegYear := 2024 } == 5175
#guard (p10seVeh[1]!).amount 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2024 } == 9010
#guard (p10seVeh[2]!).amount 2025 { kind := "car", co2GKm := 120, fuel := .diesel, firstRegYear := 2024 } == 7047
#guard (p10seVeh[3]!).amount 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2015 } == 1218
#guard (p10seVeh[5]!).amount 2025 { kind := "car", co2GKm := 130, fuel := .diesel, firstRegYear := 2012 } == 2093
#guard (p10seVeh[1]!).amount 2025 { kind := "car", co2GKm := 0, fuel := .electric, firstRegYear := 2024 } == 360
#guard p17seVeh.length == 11
#guard (p17seVeh[5]!).amount 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2015 } == 1218
#guard (p17seVeh[6]!).computes 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2022, firstRegMonth := 3 }
#guard !(p17seVeh[6]!).computes 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2022, firstRegMonth := 6 }
#guard (p17seVeh[3]!).computes 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2022, firstRegMonth := 6 }
#guard !(p17seVeh[3]!).computes 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2022 }

end SeGlobal.Other
