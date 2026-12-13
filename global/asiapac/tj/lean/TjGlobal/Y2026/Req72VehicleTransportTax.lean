import TaxKernel.Global2
import TjGlobal.Y2026.Budget
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tajikistan 2026: Transport Tax and Electric / Hybrid Motor-Power Conversion Note (OECD 5200)

Tax year 2026 only.

## Statutory basis (2026)
- **Calculation indicator (2026)**: Law of the Republic of Tajikistan on the State Budget for 2026
  No. 2203 of 1 December 2025, Art. 24(1) (`https://jumhuriyat.tj/7201-onuni-umurii-toikiston-dar-borai-bueti-davlatii-umurii-toikiston-baroi-soli-2026.html`,
  held copy `budget26_law.html.gz`, sha256 `06a5b4b4937e9b6588837eff1ba953ee34205047201920d860fe236d7a3a81ff`):
  "Аз 1 январи соли 2026 нишондиҳанда барои ҳисобҳо ... ба андозаи 78 сомонӣ муқаррар карда шавад." -> **78 TJS**.
- **Tax Code of the Republic of Tajikistan (2022), Chapter 48 §3 (Arts. 357–362)** — local property tax:
  - Edition of 17 December 2025 (incorporating Law No. 2160 of 15 April 2025; `https://andoz.tj/docs/kodex/Tax-Code__17_12_2025-RT_tj.pdf`,
    held copy `tj_tc_20251217_tj.pdf`, sha256 `240fb32506c5b7630495ba33e172b58834a47c92a58760c9d9d2627b04f8d91b`):
    rates in force from 1 January 2026 through 16 June 2026 (`jan2026` period).
  - Edition of 17 June 2026 (incorporating Law No. 2283 of 17 June 2026; `https://andoz.tj/docs/kodex/TaxKodex.pdf`,
    held copy `tj_tc_20260617_tj.pdf`, sha256 `871545b22cff88c9c8e28268945de6496eeb867d40197ca4f02916225605fb0e`):
    amended rates in force from 17 June 2026 (`jun2026` period).
- **Art. 358(3)–(4) (Object of taxation)**:
  "3. Новобаста ба корношоямии воситаи нақлиёт ва бо сабабҳои гуногун истифода нагардидани он, инчунин дар қайди
  давлатӣ набудани воситаи нақлиёт, андозсупоранда уҳдадор аст андоз аз воситаҳои нақлиётро пардохт намояд.
  4. Воситаи нақлиёт объекти андозбандӣ дониста намешавад, агар он бо тартиби муқаррарнамудаи санадҳои меъёрии
  ҳуқуқӣ аз қайди давлатӣ ва аз ҳисоб бароварда шуда бошад."
- **Art. 359 (Tax base)**:
  "Манбаи андоз аз воситаҳои нақлиёт иқтидори муҳаррики воситаи нақлиёт мебошад, ки бо воҳидҳои қувваи асп ё воҳиди
  истифодаи қувваи барқ ё килограмм-фишори муҳаррики реактивӣ ифода меёбад."
- **Art. 360(1) Table (% of calculation indicator, 78 TJS in 2026)**:
  - Motorcycles and scooters (`Мотосикл ва мотороллерҳо`): **2.5%** per HP (both periods).
  - Passenger cars (`Автомобилҳои сабукрав`):
    - `jan2026` (1 Jan–16 Jun 2026, Law No. 2160): up to 250 HP **12%**; over 250 to 350 HP **15%**; over 350 HP **20%**.
    - `jun2026` (from 17 Jun 2026, Law No. 2283): up to 350 HP **20%**; over 350 HP **30%**.
  - Buses and minibuses (`Автобусҳо` / `Автобусҳо ва микроавтобусҳо`): `jan2026` **15%**; `jun2026` **20%** per HP.
  - Trucks (`Автомобилҳои боркаш`):
    - payload ≤ 40 t: `jan2026` **15%**; `jun2026` **20%** per HP.
    - payload > 40 t: `jan2026` **20%**; `jun2026` **25%** per HP.
  - Tractors and non-agricultural construction/self-propelled machinery: **4%** per HP.
  - Snowmobiles and motorised sleds (`Барфгард, чанаҳои муҳаррикдор`): **3.8%** per HP.
  - Watercraft (`Заврақҳо, киштиҳои муҳаррикдор, яхтаҳо, киштиҳои бодбондор, обгардҳои муҳаррикдор`): **15%** per HP.
  - Rail locomotives (`Локомотивҳои дар роҳи оҳан истифодашаванда`): **2%** per HP.
  - Aircraft (`Ҳавопаймоҳо, чархболҳо ва воситаҳои нақлиёти дигари ҳавоӣ`): **15%** per kg jet thrust.
- **Art. 360(1) Note (`Эзоҳ`) — Electric and Hybrid Motor-Power Conversion**:
  "Эзоҳ: Барои объектҳои андозбандие, ки иқтидори муҳаррики онҳо пурра бо қувваи барқ ифода ёфтааст, 50 фоизи
  меъёрҳои дар ҷадвал муқарраршуда барои ҳар 1 кВт соат истифода карда мешавад. Барои автомобилҳои дорои ҳам
  муҳарики дарунсӯз ва ҳам барқӣ андоз аз рӯи муҳарике, ки иқтидори баландтар дорад ва агар иқтидораш баробар бошад,
  аз рӯи иқтидори муҳарики дарунсӯз ҳисоб карда мешавад."
  - Fully electric vehicles: **50%** of the applicable table rate per **1 kW** (`engineKw`).
    Passenger-car power brackets in the table are stated in HP (`қувваи асп`); metric HP conversion (`1 kW = 1.35962 HP`)
    determines the bracket (`≤ 250`, `250–350`, `> 350` HP), while the tax base is `engineKw`.
  - Hybrid / plug-in hybrid vehicles: compared in common physical power units (`kw * 135962` vs `hp * 100000`).
    If the electric motor has strictly higher power, taxed at 50% of the table rate per kW (`engineKw`);
    if the ICE has higher or equal power, taxed at 100% of the table rate per HP (`engineHp`/`fiscalHp`).
- **Art. 361 (Exemptions)**:
  - Agricultural tractors/combines (`agriculturalMachinery`), public-transport passenger buses/trolleybuses
    (`publicTransportBus`), special medical vehicles (`medicalVehicle`), special military vehicles (`militaryVehicle`),
    industrial rail transport excluding locomotives (`industrialRail`), vehicles of Tajikistan football-sector entities
    (`footballEntity`, Law No. 2143 of 11.02.2025).
  - One passenger car belonging to a Group I or II disabled person (`disabledGroup1or2`: `"як автомобили сабукрав"`),
    or to listed Heroes / Order holders / WWII & Chernobyl veterans (`veteranOrHero`: `"як автомобили сабукрав"`).
    A second passenger car of the same person is taxed normally.
- **Art. 362(1)–(2) (Payment)**:
  Paid annually to the local budget (`level := .local`) of vehicle registration; no monthly proration.
  Re-registered/purchased vehicle is exempt for the calendar year if the prior owner already paid (`priorOwnerPaid`).

## Provision conditions
- Annual calculation indicator 78 TJS (2026): **modelled**.
- 2026 rate schedule change on 17 June 2026 (Law No. 2283): **modelled** via `ratePeriod` or `eventDate`.
- Vehicle category & passenger-car HP / truck 40 t payload brackets: **modelled**.
- Electric vehicle 50% per kW conversion note (Art. 360(1) Note): **modelled**.
- Hybrid higher-powered engine selection & ICE tie-breaker (Art. 360(1) Note): **modelled**.
- Deregistered & written-off exclusion (Art. 358(4)): **input flag** (`deregistered`).
- Art. 361 exemptions including 1-passenger-car cap for disabled/veterans: **input flag** (`exemptReason`) + **modelled** cap.
- Prior-owner paid for calendar year (Art. 362(2)): **input flag** (`priorOwnerPaid`).
- Parallel text missing Art. 360(1) Note comparison mode: **input flag** (`textVariant = "parallelNoNote"`).
- Sub-national variation: none (Art. 360 sets uniform national rates paid to the local budget of registration).
- Government list of taxable vehicle subtypes (Art. 358(1)): **not modelled** beyond Art. 360(1) categories.

## Input keys (JSON, `schema: "global/2.0"`)
Reads vehicles from:
1. Standard `assets` entries with `"kind": "vehicle"` (`CanonGlobal.vehicles`),
2. `company.vehicles` when `entity == "company"` (`CanonGlobal.vehicles`), and
3. Top-level `"vehicles"` array on the input JSON (convenience for household lines).
Absent / empty -> silent (no charges, no notes).

Fields on each vehicle record:
- `vehicleKind` or `kind` (String, default `"car"`): `"car"` (`"passenger"`, `"sedan"`, `"suv"`, `"ev"`),
  `"motorcycle"` (`"scooter"`), `"bus"` (`"minibus"`, `"trolleybus"`), `"truck"` (`"lorry"`, `"van"`, `"cargo"`),
  `"tractor"` (`"construction"`, `"machinery"`), `"snowmobile"` (`"motorSled"`),
  `"boat"` (`"watercraft"`, `"yacht"`, `"motorboat"`, `"sailboat"`, `"jetski"`),
  `"locomotive"` (`"railLocomotive"`), `"aircraft"` (`"airplane"`, `"helicopter"`).
- `fuel` (String, default `"unknown"`): `"electric"`, `"hybrid"`, `"pluginHybrid"`, `"petrol"`, `"diesel"`, etc.
- `engineKw` or `kw` (Int): electric motor power in kW (required for electric and hybrid vehicles).
- `engineHp`, `horsepower`, `hp`, or `fiscalHp` (Int): ICE power in horsepower (required for ICE and hybrid vehicles).
- `jetThrustKg` (Int): jet engine thrust in kg (required for aircraft).
- `payloadTonnes` (Int, default `0`; or `payloadKg` converted via `payloadKg > 40000`): truck payload threshold (40 t).
- `person` (Nat, default `0`): owner index within household (used for the 1-passenger-car cap under Art. 361).
- `ratePeriod` (String, optional): `"jan2026"` (1 Jan–16 Jun 2026 rates) or `"jun2026"` (from 17 Jun 2026 rates);
  if omitted, determined from `eventDate` (`< "2026-06-17"` -> `jan2026`, `>= "2026-06-17"` -> `jun2026`).
- `deregistered` (Bool, default `false`): deregistered and written off per Art. 358(4) -> 0 tax.
- `priorOwnerPaid` (Bool, default `false`): prior owner paid transport tax for the calendar year (Art. 362(2)) -> 0 tax.
- `exemptReason` (String, default `""`): `"agriculturalMachinery"`, `"publicTransportBus"`, `"medicalVehicle"`,
  `"militaryVehicle"`, `"industrialRail"`, `"footballEntity"`, `"disabledGroup1or2"`, `"veteranOrHero"`.
- `textVariant` (String, default `"tj"`): `"tj"` applies authentic Tajik Art. 360(1) Note;
  `"parallelNoNote"` models parallel text omitting Art. 360(1) Note (no 50% EV conversion) and emits an `unsupported` note.
-/

namespace TjGlobal.Y2026.Req72VehicleTransportTax
open Lean TaxKernel TaxKernel.Global

/-- 2026 calculation indicator in TJS (State Budget Law 2026 No. 2203, Art. 24(1)). -/
def indicator26 : Int := Budget.indicator26

/-- Effective date of Law No. 2283 of 17 June 2026 amending Art. 360(1) table rates. -/
def amendmentDate26 : String := "2026-06-17"

/-- Metric horsepower per kilowatt scaled by 100,000 (`1 kW = 1.35962 metric HP`). -/
def hpPerKwScaled : Int := 135962
def scaleFactor : Int := 100000

inductive VehCategory where
  | motorcycle
  | car
  | bus
  | truck
  | tractor
  | snowmobile
  | watercraft
  | locomotive
  | aircraft
  | other (raw : String)
  deriving Repr, DecidableEq, BEq

def parseCategory (s : String) : VehCategory :=
  match s.trimAscii.toString.toLower with
  | "" | "car" | "passenger" | "passengercar" | "passenger_car" | "sedan" | "suv" | "hatchback" | "coupe" | "wagon" | "ev" | "auto" => .car
  | "motorcycle" | "moto" | "motorbike" | "scooter" | "moped" => .motorcycle
  | "bus" | "minibus" | "trolleybus" | "coach" => .bus
  | "truck" | "lorry" | "cargo" | "van" | "hgv" | "pickup" => .truck
  | "tractor" | "construction" | "machinery" | "selfpropelled" | "self_propelled" => .tractor
  | "snowmobile" | "motorsled" | "motor_sled" => .snowmobile
  | "boat" | "watercraft" | "yacht" | "motorboat" | "sailboat" | "jetski" | "ship" => .watercraft
  | "locomotive" | "raillocomotive" | "rail_locomotive" => .locomotive
  | "aircraft" | "airplane" | "plane" | "helicopter" | "jet" => .aircraft
  | other => .other other

inductive RatePeriod where
  | jan2026  -- 1 Jan 2026 - 16 Jun 2026 (Law No. 2160 of 15.04.2025)
  | jun2026  -- From 17 Jun 2026 (Law No. 2283 of 17.06.2026)
  deriving Repr, DecidableEq, BEq

def parseRatePeriod (rawPeriod : String) (evDate : String) : RatePeriod :=
  match rawPeriod.trimAscii.toString.toLower with
  | "jan2026" | "prejun2026" | "2025-04-15" | "law2160" | "h1" => .jan2026
  | "jun2026" | "postjun2026" | "2026-06-17" | "law2283" | "h2" => .jun2026
  | _ => if evDate != "" && evDate < amendmentDate26 then .jan2026 else .jun2026

def isParallelNoNote (variant : String) : Bool :=
  match variant.trimAscii.toString.toLower with
  | "parallelnonote" | "parallel_no_note" | "nonote" | "no_note" | "ru_no_note" | "en_no_note" => true
  | _ => false

/-- L057 (reviewer D5 2026-12-12): the art. 361 exemption claimed for a vehicle (`exemptReason` / `exemption`, trimmed and
lower-cased, with the spellings the input documentation lists); was a String matched in `checkExemption`. `none` is no
claim; `other` an unlisted text, which exempts nothing (as before). -/
inductive TjExemption where
  | agricultural | publicTransport | medical | military | industrialRail | football | disabled | veteran | none
  | other (text : String)
  deriving Repr, BEq, Inhabited
def TjExemption.ofString : String → TjExemption
  | "agricultural" | "agriculturalmachinery" | "agricultural_machinery" => .agricultural
  | "publictransport" | "publictransportbus" | "public_transport_bus" => .publicTransport
  | "medical" | "medicalvehicle" | "medical_vehicle" => .medical
  | "military" | "militaryvehicle" | "military_vehicle" => .military
  | "industrialrail" | "industrial_rail" => .industrialRail
  | "football" | "footballentity" | "football_entity" => .football
  | "disabled" | "disabledgroup1or2" | "disabled_group_1_or_2" => .disabled
  | "veteran" | "hero" | "veteranorhero" | "veteran_or_hero" => .veteran
  | "" => .none
  | s => .other s
-- provenance: regression (every spelling the old match accepted reads as its exemption)
#guard [("agricultural_machinery", TjExemption.agricultural), ("publictransportbus", .publicTransport),
  ("medical_vehicle", .medical), ("militaryvehicle", .military), ("industrial_rail", .industrialRail),
  ("footballentity", .football), ("disabledgroup1or2", .disabled), ("hero", .veteran), ("", .none),
  ("pensioner", .other "pensioner")].all fun (s, e) => TjExemption.ofString s == e

structure VehInput where
  category : VehCategory := .car
  fuel : VehicleFuel := .unknown
  engineKw : Int := -1
  engineHp : Int := -1
  jetThrustKg : Int := -1
  payloadOver40t : Bool := false
  person : Nat := 0
  period : RatePeriod := .jun2026
  deregistered : Bool := false
  priorOwnerPaid : Bool := false
  exemptReason : TjExemption := .none
  textVariant : String := "tj"
  source : String := "vehicle 1"
  deriving Repr, Inhabited, BEq

def firstPosInt (xs : List Int) : Int :=
  match xs with
  | [] => -1
  | x :: rest => if x > 0 then x else firstPosInt rest

def readVehInput (v : Vehicle) (j : Json) (evDate : String) : VehInput :=
  let kindStr :=
    let vk := TaxKernel.K.«vehicleKind».str j
    if vk != "" then vk else
    let k := TaxKernel.K.«kind».str j
    if k != "" && k.toLower != "vehicle" then k else v.kind.text
  let kw := firstPosInt [v.engineKw, TaxKernel.K.«engineKw».int j (-1), TaxKernel.K.«kw».int j (-1)]
  let hp := firstPosInt [TaxKernel.K.«engineHp».int j (-1), TaxKernel.K.«horsepower».int j (-1), TaxKernel.K.«hp».int j (-1), v.fiscalHp]
  let thrust := firstPosInt [TaxKernel.K.«jetThrustKg».int j (-1), TaxKernel.K.«thrustKg».int j (-1)]
  let payloadT := TaxKernel.K.«payloadTonnes».int j (-1)
  let payloadKg := TaxKernel.K.«payloadKg».int j (-1)
  let over40t :=
    if payloadT > 0 then payloadT > 40
    else if payloadKg > 0 then payloadKg > 40000
    else TaxKernel.K.«payloadOver40t».bool j false
  let rawPeriod := TaxKernel.K.«ratePeriod».str j
  let exReason := TaxKernel.K.«exemptReason».str j (TaxKernel.K.«exemption».str j)
  { category := parseCategory kindStr,
    fuel := v.fuel,
    engineKw := kw,
    engineHp := hp,
    jetThrustKg := thrust,
    payloadOver40t := over40t,
    person := v.person,
    period := parseRatePeriod rawPeriod evDate,
    deregistered := TaxKernel.K.«deregistered».bool j false,
    priorOwnerPaid := TaxKernel.K.«priorOwnerPaid».bool j false,
    exemptReason := TjExemption.ofString exReason.trimAscii.toString.toLower,
    textVariant := TaxKernel.K.«textVariant».str j "tj",
    source := if v.source != "" then v.source else "vehicle" }

/-- All vehicle records of the entity: standard `vehicleRecords g` (`assets` with `kind = "vehicle"`
    and `company.vehicles`), plus optional `household.vehicles` and top-level `"vehicles"` arrays. -/
def vehInputsOf (g : CanonGlobal) : List VehInput :=
  let evDate := eventDate g
  let stdRecs := (vehicleRecords g).map fun (v, j, _) => readVehInput v j evDate
  let hhRecs :=
    if g.entity == .household then
      let hj := match g.raw.getObjVal? TaxKernel.K.«household».name with | .ok h => h | .error _ => Json.null
      (TaxKernel.K.«vehicles».arr hj).toList.zipIdx.map fun (j, k) =>
        let v := Vehicle.ofJson j g.year (kindKey := "kind") (source := s!"household vehicle {k + 1}")
        readVehInput v j evDate
    else []
  let topRecs :=
    (TaxKernel.K.«vehicles».arr g.raw).toList.zipIdx.map fun (j, k) =>
      let v := Vehicle.ofJson j g.year (kindKey := "kind") (source := s!"vehicle {k + 1}")
      readVehInput v j evDate
  stdRecs ++ hhRecs ++ topRecs

/-- Passenger-car power bracket rate in basis points (100% = 10,000 bps) of the calculation indicator.
    `hpScaled` is power in metric HP × 100,000 (`hp * 100000` for ICE, `kw * 135962` for EV). -/
def passengerCarRateBps (period : RatePeriod) (hpScaled : Int) : Int :=
  match period with
  | .jan2026 =>
    if hpScaled ≤ 250 * scaleFactor then 1200
    else if hpScaled ≤ 350 * scaleFactor then 1500
    else 2000
  | .jun2026 =>
    if hpScaled ≤ 350 * scaleFactor then 2000
    else 3000

/-- Table rate in basis points (100% = 10,000 bps) per unit from Tax Code Art. 360(1). -/
def tableRateBps? (cat : VehCategory) (period : RatePeriod) (hpScaled : Int) (payloadOver40t : Bool) : Option Int :=
  match cat with
  | .motorcycle => some 250
  | .car => some (passengerCarRateBps period hpScaled)
  | .bus => some (match period with | .jan2026 => 1500 | .jun2026 => 2000)
  | .truck =>
    some (match period with
      | .jan2026 => if payloadOver40t then 2000 else 1500
      | .jun2026 => if payloadOver40t then 2500 else 2000)
  | .tractor => some 400
  | .snowmobile => some 380
  | .watercraft => some 1500
  | .locomotive => some 200
  | .aircraft => some 1500
  | .other _ => none

/-- Full-rate annual tax in whole TJS (rounded down): `units * rateBps * indicator26 / 10000`. -/
def taxFull (units rateBps : Int) : Int :=
  divR .down (units * rateBps * indicator26) 10000

/-- Electric 50% Art. 360(1) Note annual tax in whole TJS (rounded down):
    `kw * rateBps * 50% * indicator26 / 10000 = kw * rateBps * indicator26 / 20000`. -/
def taxElectricHalf (kw rateBps : Int) : Int :=
  divR .down (kw * rateBps * indicator26) 20000

inductive EvalResult where
  | charged (c : Charge) (note : Option String := none)
  | missing (note : String)
  deriving Repr

/-- Track 1-passenger-car exemption usage per person for Art. 361 (disabled group I/II and veterans/heroes). -/
structure ExemptState where
  disabledUsed : List Nat := []
  veteranUsed : List Nat := []
  deriving Repr, Inhabited

def checkExemption (st : ExemptState) (v : VehInput) : Option String × ExemptState :=
  if v.deregistered then
    (some "Tax Code TJ art. 358(4): deregistered and written-off vehicle is not an object of taxation", st)
  else if v.priorOwnerPaid then
    (some "Tax Code TJ art. 362(2): no transport tax upon re-registration where prior owner already paid for the calendar year", st)
  else
    match v.exemptReason with
    | .agricultural =>
      (some "Tax Code TJ art. 361 indent 1: agricultural tractors and combines exempt", st)
    | .publicTransport =>
      if v.category == .bus then
        (some "Tax Code TJ art. 361 indent 2: public passenger transport bus/trolleybus exempt", st)
      else (none, st)
    | .medical =>
      (some "Tax Code TJ art. 361 indent 3: special medical vehicle exempt", st)
    | .military =>
      (some "Tax Code TJ art. 361 indent 4: special military vehicle exempt", st)
    | .industrialRail =>
      if v.category != .locomotive then
        (some "Tax Code TJ art. 361 indent 6: industrial rail transport (excluding locomotives) exempt", st)
      else (none, st)
    | .football =>
      (some "Tax Code TJ art. 361 indent 8 (Law No. 2143 of 11.02.2025): Tajikistan football-sector vehicle exempt", st)
    | .disabled =>
      if v.category == .car && !(st.disabledUsed.contains v.person) then
        (some "Tax Code TJ art. 361 indent 5: one passenger car of a Group I or II disabled person exempt",
         { st with disabledUsed := v.person :: st.disabledUsed })
      else (none, st)
    | .veteran =>
      if v.category == .car && !(st.veteranUsed.contains v.person) then
        (some "Tax Code TJ art. 361 indent 7: one passenger car of a listed Hero/Order holder/veteran exempt",
         { st with veteranUsed := v.person :: st.veteranUsed })
      else (none, st)
    | _ => (none, st)

def periodLabel : RatePeriod → String
  | .jan2026 => "Jan–16 Jun 2026 (Law No. 2160 of 15.04.2025)"
  | .jun2026 => "from 17 Jun 2026 (Law No. 2283 of 17.06.2026)"

def evalVehicle (st : ExemptState) (v : VehInput) : EvalResult × ExemptState :=
  let (exOpt, st') := checkExemption st v
  match exOpt with
  | some why =>
    let baseUnit := firstPosInt [v.engineKw, v.engineHp, v.jetThrustKg]
    let base := if baseUnit > 0 then baseUnit else 0
    let c := charge .useOfGoods "Transport tax (exempt/excluded)" base (fun _ => 0) (fun _ => 0) 0 false
      (event := v.source) (level := .local) (bearer := .entity) (statute := why)
    (.charged c none, st')
  | none =>
    match v.category with
    | .other raw =>
      (.missing s!"5200 transport tax ({v.source}): unrecognised vehicle category '{raw}' (Tax Code art. 360(1))", st')
    | .aircraft =>
      if v.jetThrustKg ≤ 0 then
        (.missing s!"5200 transport tax ({v.source}): aircraft requires jetThrustKg (Tax Code arts. 359, 360(1))", st')
      else
        let due := taxFull v.jetThrustKg 1500
        let c := charge .useOfGoods "Transport tax (aircraft)" v.jetThrustKg (fun b => b) (fun _ => due) 0 false
          (event := v.source) (level := .local) (bearer := .entity)
          (statute := s!"Tax Code TJ arts. 359, 360(1): 15% of 78 TJS calculation indicator per kg jet thrust ({periodLabel v.period})")
        (.charged c none, st')
    | _ =>
      match v.fuel with
      | .electric =>
        if v.engineKw ≤ 0 then
          (.missing s!"5200 transport tax ({v.source}): electric vehicle requires engineKw (Tax Code arts. 359, 360(1) Note)", st')
        else
          let hpScaled := v.engineKw * hpPerKwScaled
          match tableRateBps? v.category v.period hpScaled v.payloadOver40t with
          | none => (.missing s!"5200 transport tax ({v.source}): unsupported vehicle category", st')
          | some rateBps =>
            if isParallelNoNote v.textVariant then
              let due := taxFull v.engineKw rateBps
              let c := charge .useOfGoods "Transport tax (electric vehicle, parallel text without Note)" v.engineKw
                (fun b => b) (fun _ => due) 0 false
                (event := v.source) (level := .local) (bearer := .entity)
                (statute := s!"Tax Code TJ art. 360(1) parallel text omitting Note: 100% of table rate ({rateBps / 100}.{rateBps % 100}%) × 78 TJS per kW ({periodLabel v.period}); authentic Tajik text grants 50% conversion under Note")
              let note := some s!"5200 Tax Code TJ art. 360(1) Note text divergence ({v.source}): authentic Tajik text applies 50% of table rate per kW for fully electric vehicles; parallelNoNote variant applied without 50% Note."
              (.charged c note, st')
            else
              let due := taxElectricHalf v.engineKw rateBps
              let c := charge .useOfGoods "Transport tax (electric vehicle, art. 360(1) Note)" v.engineKw
                (fun b => b) (fun _ => due) 0 false
                (event := v.source) (level := .local) (bearer := .entity)
                (statute := s!"Tax Code TJ art. 360(1) Note (authentic Tajik text): 50% of table rate per kW × 78 TJS calculation indicator ({periodLabel v.period})")
              (.charged c none, st')
      | .hybrid | .pluginHybrid =>
        if v.engineHp ≤ 0 || v.engineKw ≤ 0 then
          (.missing s!"5200 transport tax ({v.source}): hybrid vehicle requires both ICE power (engineHp/fiscalHp) and electric motor power (engineKw) to select higher-powered engine (Tax Code art. 360(1) Note)", st')
        else
          let elecHpScaled := v.engineKw * hpPerKwScaled
          let iceHpScaled := v.engineHp * scaleFactor
          if elecHpScaled > iceHpScaled then
            match tableRateBps? v.category v.period elecHpScaled v.payloadOver40t with
            | none => (.missing s!"5200 transport tax ({v.source}): unsupported vehicle category", st')
            | some rateBps =>
              let due := if isParallelNoNote v.textVariant then taxFull v.engineKw rateBps else taxElectricHalf v.engineKw rateBps
              let (taxName, stat, noteOpt) :=
                if isParallelNoNote v.textVariant then
                  ("Transport tax (hybrid vehicle, electric motor higher, parallel text without Note)",
                   s!"Tax Code TJ art. 360(1) parallel text omitting Note: electric motor higher, full rate per kW × 78 TJS ({periodLabel v.period})",
                   some s!"5200 Tax Code TJ art. 360(1) Note text divergence ({v.source}): parallelNoNote variant applied without 50% Note.")
                else
                  ("Transport tax (hybrid vehicle, electric motor higher, art. 360(1) Note)",
                   s!"Tax Code TJ art. 360(1) Note: hybrid taxed on higher-powered electric motor at 50% of table rate per kW × 78 TJS ({periodLabel v.period})",
                   none)
              let c := charge .useOfGoods taxName v.engineKw (fun b => b) (fun _ => due) 0 false
                (event := v.source) (level := .local) (bearer := .entity) (statute := stat)
              (.charged c noteOpt, st')
          else
            match tableRateBps? v.category v.period iceHpScaled v.payloadOver40t with
            | none => (.missing s!"5200 transport tax ({v.source}): unsupported vehicle category", st')
            | some rateBps =>
              let due := taxFull v.engineHp rateBps
              let c := charge .useOfGoods "Transport tax (hybrid vehicle, ICE motor higher/equal, art. 360(1) Note)" v.engineHp
                (fun b => b) (fun _ => due) 0 false
                (event := v.source) (level := .local) (bearer := .entity)
                (statute := s!"Tax Code TJ art. 360(1) Note: hybrid taxed on ICE motor (higher or equal power) at table rate per HP × 78 TJS ({periodLabel v.period})")
              (.charged c none, st')
      | _ =>
        if v.engineHp ≤ 0 then
          (.missing s!"5200 transport tax ({v.source}): motor vehicle requires engineHp/fiscalHp (Tax Code arts. 359, 360(1))", st')
        else
          let iceHpScaled := v.engineHp * scaleFactor
          match tableRateBps? v.category v.period iceHpScaled v.payloadOver40t with
          | none => (.missing s!"5200 transport tax ({v.source}): unsupported vehicle category", st')
          | some rateBps =>
            let due := taxFull v.engineHp rateBps
            let c := charge .useOfGoods "Transport tax (motor vehicle)" v.engineHp
              (fun b => b) (fun _ => due) 0 false
              (event := v.source) (level := .local) (bearer := .entity)
              (statute := s!"Tax Code TJ art. 360(1): table rate per HP × 78 TJS calculation indicator ({periodLabel v.period})")
            (.charged c none, st')

def evalAll (vs : List VehInput) : List EvalResult :=
  let rec go (st : ExemptState) : List VehInput → List EvalResult
    | [] => []
    | v :: rest =>
      let (res, st') := evalVehicle st v
      res :: go st' rest
  go {} vs

def family : Family :=
  { name := "5200 transport tax and electric vehicle motor-power conversion (Tax Code arts. 357-362)"
    covers := [.useOfGoods]
    run := fun _ g _ =>
      if g.year != 2026 then []
      else (evalAll (vehInputsOf g)).filterMap fun
        | .charged c _ => some c
        | .missing _ => none }

def unsupported (g : CanonGlobal) : List String :=
  if g.year != 2026 then []
  else (evalAll (vehInputsOf g)).filterMap fun
    | .charged _ noteOpt => noteOpt
    | .missing note => some note

/-! ## Unit checks -/

-- 150 kW electric passenger car, Jan–16 Jun 2026 (Law No. 2160: 12% × 50% × 78 TJS × 150 kW = 702 TJS)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .car, fuel := .electric, engineKw := 150, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [702]

-- 150 kW electric passenger car, from 17 Jun 2026 (Law No. 2283: 20% × 50% × 78 TJS × 150 kW = 1,170 TJS)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .car, fuel := .electric, engineKw := 150, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [1170]

-- 150 kW EV parallel text omitting Note (no 50% reduction): Jan 2026 -> 1,404 TJS; Jun 2026 -> 2,340 TJS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .car, fuel := .electric, engineKw := 150, period := .jan2026, textVariant := "parallelNoNote" }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [1404]
#guard ((evalAll [{ category := .car, fuel := .electric, engineKw := 150, period := .jun2026, textVariant := "parallelNoNote" }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [2340]

-- High-power electric car: 300 kW (~408 HP > 350 HP) -> Jun 2026 30% × 50% × 78 × 300 = 3,510 TJS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .car, fuel := .electric, engineKw := 300, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [3510]

-- ICE passenger car brackets (Jan 2026 vs Jun 2026):
-- 200 HP: Jan 2026 12% × 78 × 200 = 1,872 TJS; Jun 2026 20% × 78 × 200 = 3,120 TJS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 200, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [1872]
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 200, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [3120]
-- 300 HP: Jan 2026 15% × 78 × 300 = 3,510 TJS; Jun 2026 20% × 78 × 300 = 4,680 TJS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 300, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [3510]
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 300, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [4680]
-- 400 HP: Jan 2026 20% × 78 × 400 = 6,240 TJS; Jun 2026 30% × 78 × 400 = 9,360 TJS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 400, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [6240]
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 400, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [9360]

-- Hybrid: electric motor strictly higher (150 kW ≈ 204 HP > 120 HP ICE) -> taxed on electric motor (1,170 TJS in Jun 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .car, fuel := .hybrid, engineHp := 120, engineKw := 150, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [1170]
-- Hybrid: ICE motor higher (200 HP > 100 kW ≈ 136 HP) -> taxed on ICE motor (20% × 78 × 200 = 3,120 TJS in Jun 2026)
#guard ((evalAll [{ category := .car, fuel := .pluginHybrid, engineHp := 200, engineKw := 100, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [3120]

-- Truck <= 40t vs > 40t (Jun 2026: 20% vs 25% of 78 TJS on 300 HP -> 4,680 vs 5,850 TJS)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .truck, fuel := .diesel, engineHp := 300, payloadOver40t := false, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [4680]
#guard ((evalAll [{ category := .truck, fuel := .diesel, engineHp := 300, payloadOver40t := true, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [5850]

-- Motorcycle (2.5% × 78 × 100 HP = 195 TJS), Snowmobile (3.8% × 78 × 100 HP = 296 TJS), Aircraft (15% × 78 × 1000 kg = 11,700 TJS)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .motorcycle, fuel := .petrol, engineHp := 100, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [195]
#guard ((evalAll [{ category := .snowmobile, fuel := .petrol, engineHp := 100, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [296]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [{ category := .aircraft, jetThrustKg := 1000, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [11700]

-- Art. 361 disabledGroup1or2: 1st passenger car exempt (0), 2nd passenger car taxed (1,170 TJS)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [
  { category := .car, fuel := .electric, engineKw := 150, person := 0, exemptReason := .disabled, period := .jun2026 },
  { category := .car, fuel := .electric, engineKw := 150, person := 0, exemptReason := .disabled, period := .jun2026 }
]).filterMap fun | .charged c _ => some c.due | .missing _ => none) == [0, 1170]

-- Art. 358(4) deregistered and Art. 362(2) priorOwnerPaid -> 0 TJS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((evalAll [
  { category := .car, fuel := .electric, engineKw := 150, deregistered := true, period := .jun2026 },
  { category := .car, fuel := .electric, engineKw := 150, priorOwnerPaid := true, period := .jun2026 }
]).filterMap fun | .charged c _ => some c.due | .missing _ => none) == [0, 0]

-- Absent vehicles -> silent (no charges)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] { id := "TJ_veh360", year := 2026, entity := .household, household := { id := "TJ_veh360" } } []).map (·.due)) == []

private def ev150Raw : Json :=
  Json.mkObj [("vehicles", Json.arr #[Json.mkObj [("kind", Json.str "car"), ("fuel", Json.str "electric"), ("engineKw", Json.num 150)]])]

private def ev150JanRaw : Json :=
  Json.mkObj [("vehicles", Json.arr #[Json.mkObj [("kind", Json.str "car"), ("fuel", Json.str "electric"), ("engineKw", Json.num 150), ("ratePeriod", Json.str "jan2026")]])]

-- Non-2026 year -> silent even if vehicle present
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] { id := "TJ_2025", year := 2025, entity := .household, household := { id := "TJ_2025" }, raw := ev150Raw } []).map (·.due)) == []

-- 2026 top-level vehicles EV -> 1,170 TJS (default eventDate 2026-07-01 >= 2026-06-17)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] { id := "TJ_veh360", year := 2026, entity := .household, household := { id := "TJ_veh360" }, raw := ev150Raw } []).map (·.due)) == [1170]

-- 2026 top-level vehicles EV with ratePeriod=jan2026 -> 702 TJS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] { id := "TJ_veh360", year := 2026, entity := .household, household := { id := "TJ_veh360" }, raw := ev150JanRaw } []).map (·.due)) == [702]

/- Table rates x 78 TJS / 10 000 bp, rounded down: car 249 hp x 12 % = 2 330.6; 251 x 15 % = 2 936.7; 351 x 20 % = 5 475.6 (Jan 2026 text);
from 17.06.2026: 349 x 20 % = 5 444.4; 351 x 30 % = 8 213.4; tractor 123 x 4 % = 383.76; locomotive 987 x 2 % = 1 539.7;
watercraft 157 x 15 % = 1 836.9; bus 213 x 15 % = 2 492.1 (Jan), x 20 % = 3 322.8 (Jun); motorcycle 137 x 2.5 % = 267.15;
snowmobile 137 x 3.8 % = 406.06; aircraft 1 234 kg x 15 % = 14 437.8; truck 300 hp Jan: over 40 t 20 % = 4 680, up to 40 t 15 % = 3 510. -/
-- provenance: statute (Tax Code ed. 17.06.2026, exchange/law/TJ/tj_tc_20260617_tj.pdf sha256 871545b22cff88c9; in force 2026; ed. 17.12.2025 exchange/law/TJ/tj_tc_20251217_tj.pdf for the January rates): art. 360(1) table "то 250 қувваи асп 12; аз 250 то 350 15; зиёда аз 350 20" (to 16.06.2026), "то 350 қувваи асп 20; зиёда аз 350 30", "Автобусҳо 20", "боркаш то 40 тонна 20 / зиёда аз 40 тонна 25" (Law 2283 of 17.06.2026), "Мотосикл 2,5", "Тракторҳо 4", "Барфгард 3,8", "Заврақҳо 15", "Локомотивҳо 2", "Ҳавопаймоҳо 15"
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 249, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [2330]
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 251, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [2936]
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 351, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [5475]
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 349, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [5444]
#guard ((evalAll [{ category := .car, fuel := .petrol, engineHp := 351, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [8213]
#guard ((evalAll [{ category := .tractor, fuel := .diesel, engineHp := 123, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [383]
#guard ((evalAll [{ category := .locomotive, fuel := .diesel, engineHp := 987, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [1539]
#guard ((evalAll [{ category := .watercraft, fuel := .petrol, engineHp := 157, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [1836]
#guard ((evalAll [{ category := .bus, fuel := .diesel, engineHp := 213, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [2492]
#guard ((evalAll [{ category := .bus, fuel := .diesel, engineHp := 213, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [3322]
#guard ((evalAll [{ category := .motorcycle, fuel := .petrol, engineHp := 137, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [267]
#guard ((evalAll [{ category := .snowmobile, fuel := .petrol, engineHp := 137, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [406]
#guard ((evalAll [{ category := .aircraft, fuel := .other, jetThrustKg := 1234, period := .jun2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [14437]
#guard ((evalAll [{ category := .truck, fuel := .diesel, engineHp := 300, payloadOver40t := true, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [4680]
#guard ((evalAll [{ category := .truck, fuel := .diesel, engineHp := 300, period := .jan2026 }]).filterMap fun
  | .charged c _ => some c.due | .missing _ => none) == [3510]
-- provenance: statute (art. 360(1) "иқтидори борбардориашон то 40 тонна" / "зиёда аз 40 тонна": 40 001 kg and 41 t are over 40 t, 40 000 kg is not)
#guard ((family.run [] { id := "TJ_tr", year := 2026, entity := .household, household := { id := "TJ_tr" }, raw := Json.mkObj [("vehicles", Json.arr #[Json.mkObj [("kind", Json.str "truck"), ("fuel", Json.str "diesel"), ("engineHp", Json.num 300), ("payloadKg", Json.num 40001), ("ratePeriod", Json.str "jan2026")]])] } []).map (·.due)) == [4680]
#guard ((family.run [] { id := "TJ_tr", year := 2026, entity := .household, household := { id := "TJ_tr" }, raw := Json.mkObj [("vehicles", Json.arr #[Json.mkObj [("kind", Json.str "truck"), ("fuel", Json.str "diesel"), ("engineHp", Json.num 300), ("payloadKg", Json.num 40000), ("ratePeriod", Json.str "jan2026")]])] } []).map (·.due)) == [3510]
#guard ((family.run [] { id := "TJ_tr", year := 2026, entity := .household, household := { id := "TJ_tr" }, raw := Json.mkObj [("vehicles", Json.arr #[Json.mkObj [("kind", Json.str "truck"), ("fuel", Json.str "diesel"), ("engineHp", Json.num 300), ("payloadTonnes", Json.num 41), ("ratePeriod", Json.str "jan2026")]])] } []).map (·.due)) == [4680]

end TjGlobal.Y2026.Req72VehicleTransportTax
