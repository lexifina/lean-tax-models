import UkGlobal.Y2026.Other

/-!
# United Kingdom 2026-27: 5200 Vehicle excise duty — motorcycles, tricycles and light goods vehicles (licences from 1 April 2026)


Tax year: 2026 (= 2026-27; licences taken out on or after 1 April 2026).
No new JSON input keys are required: reads standard `TaxKernel.Global2.Vehicle` fields (`vehicleKind`,
`engineCcm`/`engineCc`, `massKg`, `fuel`, `firstRegYear`, `firstRegMonth`/`firstRegDate`, `euroClass`, `months`).

## Official sources (all verified)
1. **Vehicle Excise and Registration Act 1994 (c. 22), Schedule 1 (consolidated text current to 21 Nov 2026)**
   - Held official copy: `global/europe/uk/law/vera1994_sch1.txt`
   - SHA-256: `c0a6705b2a4169024a5a0aba1e7da217e1f99687c5e9c7db9dcbcd497fc51985`
   - Official URL: `https://www.legislation.gov.uk/ukpga/1994/22/schedule/1`
2. **Finance Act 2026 (c. 11), s. 92 (enacted 18 March 2026; effective for licences taken out on or after 1 April 2026 per s. 92(11))**
   - Official URL: `https://www.legislation.gov.uk/ukpga/2026/11/section/92/enacted`
3. **GOV.UK Vehicle tax rate tables — Other vehicle tax rates (rates from 1 April 2026)**
   - Official URL: `https://www.gov.uk/vehicle-tax-rate-tables/other-vehicle-tax-rates`

## Statutory wording and 2026-27 figures
* **VERA 1994 Sch. 1 Part I para. 1 (General rate)**, as amended by FA 2026 s. 92(2):
  - para. 1(2): "Except in the case of an electrically propelled, or zero-emission, vehicle or a vehicle having an engine with a cylinder capacity not exceeding 1,549 cubic centimetres, the general rate is £375."
  - para. 1(2A): "In the case of an electrically propelled, or zero-emission, vehicle or a vehicle having an engine with a cylinder capacity not exceeding 1,549 cubic centimetres, the general rate is £230."
* **VERA 1994 Sch. 1 Part IB paras. 1H–1N (Light goods vehicles)**, as amended by FA 2026 s. 92(9) (TC39 / TC36):
  - para. 1H(1)–(2): applies to a vehicle first registered on or after 1 March 2001 approved as Category N1 light goods vehicle (maximum mass not exceeding 3.5 tonnes / 3,500 kg).
  - para. 1J: "The annual rate of vehicle excise duty applicable to a vehicle to which this Part of this Schedule applies is— (a) if the vehicle is not a pre-2007 or post-2008 lower-emission van or a pre-2011 electric van, £360; (b) if the vehicle is a pre-2007 or post-2008 lower-emission van or a pre-2011 electric van, £140."
  - para. 1K (pre-2007 lower-emission van): first registered on or after 1 March 2003 and before 1 January 2007, meeting Euro 4 emission limits.
  - para. 1M (post-2008 lower-emission van): first registered on or after 1 January 2009 and before 1 January 2011, powered by a compression ignition engine (diesel), meeting Euro 5 emission limits (Regulation (EC) No 715/2007 Annex 1 Table 1).
  - para. 1N (pre-2011 electric van): first registered 1 March 2003 – 31 December 2006 or 1 January 2009 – 31 December 2010, and electrically propelled or zero-emission.
* **VERA 1994 Sch. 1 Part II para. 2 (Motorcycles)**, as amended by FA 2026 s. 92(10):
  - para. 2(1): "The annual rate of vehicle excise duty applicable to a motorcycle that does not exceed 450 kilograms in weight unladen is—
    (a) if the cylinder capacity of the engine does not exceed 150 cubic centimetres or if the vehicle is electrically propelled or a zero-emission vehicle, £27;
    (b) if the vehicle is a motorbicycle and the cylinder capacity of the engine exceeds 150 cubic centimetres but does not exceed 400 cubic centimetres, £59;
    (c) if the vehicle is a motorbicycle and the cylinder capacity of the engine exceeds 400 cubic centimetres but does not exceed 600 cubic centimetres, £90;
    (d) in any other case, £125."
  - para. 2(3): `"motorcycle"` means a motorbicycle or a motortricycle.
* **VERA 1994 Sch. 2 para. 1A (Historic vehicles)**: vehicles constructed more than 40 years before 1 January 2026 (before 1986) are exempt.

## Conditions and modelling status
* Vehicle class (`vehicleKind`): modelled (`motorcycle`/`motorbike`/`motorbicycle`/`scooter`/`moped`; `tricycle`/`motortricycle`/`trike`; `van`/`lgv`/`lightGoodsVehicle`/`pickup`).
* Unladen weight <= 450 kg (Part II para. 2(1)): modelled from `massKg`; if omitted (`-1`), assumed <= 450 kg with an informational note; if `> 450`, falls to Part I para. 1 general rate (£230 / £375).
* Maximum mass <= 3,500 kg (Part IB para. 1H(2)): modelled from `massKg`; if omitted (`-1`), assumed <= 3,500 kg with an informational note; if `> 3500`, left outside this family (Part VIII HGV not modelled, grade C).
* Engine cylinder capacity (`engineCcm`): modelled; missing when needed raises grade C.
* Electrically propelled / zero-emission (`fuel` = `electric` or `hydrogen`): modelled.
* First registration date (`firstRegYear`, `firstRegMonth`/`firstRegDate`): modelled for LGVs (1 March 2001, 1 March 2003, 1 Jan 2007, 1 Jan 2009, 1 Jan 2011 boundaries; boundary years 2001/2003 without month taken as on/after 1 March with note) and historic exemption (`firstRegYear < 1986` when given).
* Emission limits for TC36 vans (paras. 1K, 1M): modelled via `euroClass` (>= 4 for para. 1K; >= 5 and diesel for para. 1M); missing when in window raises grade C.
* EC/UK N1 type-approval certificate (para. 1H(1)(b)): assumed for LGV vehicle kinds registered on/after 1 March 2001 (not separately flagged).
* Part II para. 2(3) regulatory exclusion of certain zero-emission motorcycles: not modelled (no input flag).
* 6-month / direct-debit payment surcharges (VERA 1994 s. 3(2)): not modelled (annual licence rate pro-rated by `months / 12`, consistent with `TaxKernel.Global2.Vehicle`).
* Sub-national level: none (UK-wide central government tax).
-/

namespace UkGlobal.Y2026.Req06VedNonCar
open TaxKernel TaxKernel.Global

def normKind (k : String) : String :=
  ((k.toLower.replace "_" "").replace "-" "").replace " " ""

/-- L057 (reviewer D9 2026-12-12): the VED class a vehicle's kind gives, read once from the kind's text normalised as the
rules read it (`normKind`: lower case, `_` `-` and spaces dropped): motor bicycle (motorcycle, motorbike, motorbicycle,
scooter, moped), tricycle (tricycle, motortricycle, trike), light goods vehicle (van, lgv, lightgoodsvehicle, pickup),
other. The rules branch on the class (they tested the text each time). -/
inductive UkVedClass where
  | motorbicycle | tricycle | lgv | other
  deriving Repr, DecidableEq, Inhabited, BEq

def UkVedClass.ofKind (k : VehicleKind) : UkVedClass :=
  let s := normKind k.text
  if s == "motorcycle" || s == "motorbike" || s == "motorbicycle" || s == "scooter" || s == "moped" then .motorbicycle
  else if s == "tricycle" || s == "motortricycle" || s == "trike" then .tricycle
  else if s == "van" || s == "lgv" || s == "lightgoodsvehicle" || s == "pickup" then .lgv
  else .other

-- provenance: regression (the reader on the forms the rules accepted)
#guard ["motorcycle", "Motor-Bike", "scooter", "moped", "trike", "Motor_Tricycle", "van", "LGV", "light goods vehicle", "pickup", "car", "truck"].map
  (fun t => UkVedClass.ofKind (VehicleKind.ofString t)) ==
  [.motorbicycle, .motorbicycle, .motorbicycle, .motorbicycle, .tricycle, .tricycle, .lgv, .lgv, .lgv, .lgv, .other, .other]

def isMotorbicycle (k : VehicleKind) : Bool := UkVedClass.ofKind k == .motorbicycle

def isTricycle (k : VehicleKind) : Bool := UkVedClass.ofKind k == .tricycle

def isMotorcycleOrTricycle (k : VehicleKind) : Bool :=
  isMotorbicycle k || isTricycle k

def isLgv (k : VehicleKind) : Bool := UkVedClass.ofKind k == .lgv

def isZeroEmission (v : Vehicle) : Bool :=
  v.fuel == .electric || v.fuel == .hydrogen

/-- True for vehicles claimed by this family (so `Y2026.Other.unsupported` does not report them as unmatched). -/
def handlesVehicle (v : Vehicle) : Bool :=
  isMotorcycleOrTricycle v.kind || (isLgv v.kind && v.massKg ≤ 3500)

/-- Outcome of evaluating a single handled vehicle under 2026-27 VED. -/
inductive EvalResult where
  | charge (yearAmount : Int) (statute : String)
  | exempt (reason : String)
  | missing (attr : String)
  deriving Repr, BEq

/-- VERA 1994 Sch. 1 Part I para. 1 (general rate, 2026-27: FA 2026 s. 92(2)). -/
def evalGeneralRate (v : Vehicle) (ctx : String) : EvalResult :=
  if isZeroEmission v then
    .charge 230 s!"VERA 1994 Sch. 1 Part I para. 1(2A) as amended by FA 2026 s. 92(2) ({ctx}, zero-emission/electric): £230"
  else if 0 ≤ v.engineCcm && v.engineCcm ≤ 1549 then
    .charge 230 s!"VERA 1994 Sch. 1 Part I para. 1(2A) as amended by FA 2026 s. 92(2) ({ctx}, not exceeding 1,549 cc): £230"
  else if v.engineCcm > 1549 then
    .charge 375 s!"VERA 1994 Sch. 1 Part I para. 1(2) as amended by FA 2026 s. 92(2) ({ctx}, exceeding 1,549 cc): £375"
  else
    .missing "engineCcm"

/-- VERA 1994 Sch. 1 Part II para. 2 (motorcycles and motortricycles, 2026-27: FA 2026 s. 92(10)). -/
def evalMotorcycle (v : Vehicle) : EvalResult :=
  if v.firstRegYear != 0 && v.firstRegYear < 1986 then
    .exempt "VERA 1994 Sch. 2 para. 1A: historic vehicle constructed before 1 January 1986"
  else if v.massKg > 450 then
    evalGeneralRate v "motorcycle/tricycle exceeding 450 kg unladen"
  else if isZeroEmission v then
    .charge 27 "VERA 1994 Sch. 1 Part II para. 2(1)(a) as amended by FA 2026 s. 92(10): electrically propelled or zero-emission motorcycle/tricycle (<= 450 kg unladen): £27"
  else if 0 ≤ v.engineCcm && v.engineCcm ≤ 150 then
    .charge 27 "VERA 1994 Sch. 1 Part II para. 2(1)(a) as amended by FA 2026 s. 92(10): motorcycle/tricycle not exceeding 150 cc (<= 450 kg unladen): £27"
  else if v.engineCcm < 0 then
    .missing "engineCcm"
  else if isMotorbicycle v.kind then
    if v.engineCcm ≤ 400 then
      .charge 59 "VERA 1994 Sch. 1 Part II para. 2(1)(b) as amended by FA 2026 s. 92(10): motorbicycle over 150 cc and not exceeding 400 cc (<= 450 kg unladen): £59"
    else if v.engineCcm ≤ 600 then
      .charge 90 "VERA 1994 Sch. 1 Part II para. 2(1)(c) as amended by FA 2026 s. 92(10): motorbicycle over 400 cc and not exceeding 600 cc (<= 450 kg unladen): £90"
    else
      .charge 125 "VERA 1994 Sch. 1 Part II para. 2(1)(d) as amended by FA 2026 s. 92(10): motorbicycle exceeding 600 cc (<= 450 kg unladen): £125"
  else
    .charge 125 "VERA 1994 Sch. 1 Part II para. 2(1)(d), (3) as amended by FA 2026 s. 92(10): motortricycle exceeding 150 cc (<= 450 kg unladen): £125"

def inPre2007LgvWindow (v : Vehicle) : Bool :=
  (v.firstRegYear == 2003 && (v.firstRegMonth == 0 || v.firstRegMonth ≥ 3))
  || (2004 ≤ v.firstRegYear && v.firstRegYear ≤ 2006)

def inPost2008LgvWindow (v : Vehicle) : Bool :=
  v.firstRegYear == 2009 || v.firstRegYear == 2010

/-- VERA 1994 Sch. 1 Part IB paras. 1H–1N (light goods vehicles <= 3,500 kg, 2026-27: FA 2026 s. 92(9)). -/
def evalLgv (v : Vehicle) : EvalResult :=
  if v.firstRegYear == 0 then
    .missing "firstRegYear"
  else if v.firstRegYear < 1986 then
    .exempt "VERA 1994 Sch. 2 para. 1A: historic vehicle constructed before 1 January 1986"
  else if v.firstRegYear ≤ 2000 || (v.firstRegYear == 2001 && 1 ≤ v.firstRegMonth && v.firstRegMonth ≤ 2) then
    evalGeneralRate v "light goods vehicle first registered before 1 March 2001"
  else if (inPre2007LgvWindow v || inPost2008LgvWindow v) && isZeroEmission v then
    .charge 140 "VERA 1994 Sch. 1 Part IB paras. 1J(b), 1N: pre-2011 electric/zero-emission light goods vehicle (TC36): £140"
  else if inPre2007LgvWindow v then
    if v.euroClass ≥ 4 then
      .charge 140 "VERA 1994 Sch. 1 Part IB paras. 1J(b), 1K: pre-2007 lower-emission light goods vehicle (Euro 4, TC36): £140"
    else if 0 ≤ v.euroClass then
      .charge 360 "VERA 1994 Sch. 1 Part IB para. 1J(a) as amended by FA 2026 s. 92(9): light goods vehicle not exceeding 3,500 kg (TC39): £360"
    else
      .missing "euroClass"
  else if inPost2008LgvWindow v then
    if v.fuel == .diesel then
      if v.euroClass ≥ 5 then
        .charge 140 "VERA 1994 Sch. 1 Part IB paras. 1J(b), 1M: post-2008 lower-emission diesel light goods vehicle (Euro 5, TC36): £140"
      else if 0 ≤ v.euroClass then
        .charge 360 "VERA 1994 Sch. 1 Part IB para. 1J(a) as amended by FA 2026 s. 92(9): light goods vehicle not exceeding 3,500 kg (TC39): £360"
      else
        .missing "euroClass"
    else if v.fuel == .unknown then
      .missing "fuel"
    else
      .charge 360 "VERA 1994 Sch. 1 Part IB para. 1J(a) as amended by FA 2026 s. 92(9): light goods vehicle not exceeding 3,500 kg (TC39): £360"
  else
    .charge 360 "VERA 1994 Sch. 1 Part IB para. 1J(a) as amended by FA 2026 s. 92(9): light goods vehicle not exceeding 3,500 kg (TC39): £360"

def evalVehicle (v : Vehicle) : Option EvalResult :=
  if isMotorcycleOrTricycle v.kind then some (evalMotorcycle v)
  else if isLgv v.kind && v.massKg ≤ 3500 then some (evalLgv v)
  else none

def proRataAmount (yearAmt : Int) (months : Nat) : Int :=
  if months < 12 then divR .down (yearAmt * months) 12 else yearAmt

def toCharge (v : Vehicle) (k : Nat) (yearAmt : Int) (statute : String) : Charge :=
  let amt := proRataAmount yearAmt v.months
  let note := if v.months < 12 then s!"; {v.months}/12 of the year" else ""
  charge .useOfGoods "Vehicle excise duty" 0 (fun _ => 0) (fun _ => amt)
    (event := s!"vehicle {k + 1} ({v.source})") (level := .central) (statute := statute ++ note)

def charges (g : CanonGlobal) : List Charge :=
  (g.vehicles.zipIdx).filterMap fun (v, k) =>
    match evalVehicle v with
    | some (.charge amt st) => some (toCharge v k amt st)
    | _ => none

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let missingAny := g.vehicles.any fun v =>
    match evalVehicle v with
    | some (.missing _) => true
    | _ => false
  let motoMassOmitted := g.vehicles.any fun v => isMotorcycleOrTricycle v.kind && v.massKg < 0
  let lgvMassOmitted := g.vehicles.any fun v => isLgv v.kind && v.massKg < 0
  let lgvBoundaryNoMonth := g.vehicles.any fun v =>
    isLgv v.kind && v.massKg ≤ 3500 && (v.firstRegYear == 2001 || v.firstRegYear == 2003) && v.firstRegMonth == 0
  (if missingAny then ["5200 Vehicle excise duty (motorcycles, tricycles, LGVs): a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if motoMassOmitted then ["5200 Vehicle excise duty 2026-27: motorcycle/tricycle unladen weight not given; taken as not exceeding 450 kg (VERA 1994 Sch. 1 Part II para. 2(1))"] else [])
  ++ (if lgvMassOmitted then ["5200 Vehicle excise duty 2026-27: light goods vehicle mass not given; taken as Category N1 not exceeding 3,500 kg (VERA 1994 Sch. 1 Part IB para. 1H)"] else [])
  ++ (if lgvBoundaryNoMonth then ["5200 Vehicle excise duty 2026-27: light goods vehicle registered in 2001 or 2003 without month taken as on or after 1 March"] else [])

/-- Remove car-only notes emitted by `Other.unsupported` when the vehicles that triggered them are handled here. -/
def filterOtherNotes (g : CanonGlobal) (otherVed : List VehicleTax) (notes : List String) : List String :=
  let otherVehicles := g.vehicles.filter fun v => !handlesVehicle v
  let hasTrulyUnmatched := otherVehicles.any fun v => !otherVed.any (·.selects g.year v)
  let hasOtherNewDiesel := otherVehicles.any fun v => v.fuel == .diesel && v.newReg
  let hasOtherBoundary := otherVehicles.any fun v =>
    v.firstRegYear == 2020 || v.firstRegYear == 2021 || v.firstRegYear == 2025 || v.firstRegYear == 2017
  notes.filter fun s =>
    if s == "5200 Vehicle excise duty 2026-27: a vehicle no rule reaches (cars first registered before 1985, vehicles other than cars) (grade C)" then
      hasTrulyUnmatched
    else if s == "5200 Vehicle excise duty: a new diesel car is taken as meeting Euro 6d (Table 2 for other diesels not applied)" then
      hasOtherNewDiesel
    else if s == "5200 Vehicle excise duty 2026-27: registration-date boundaries (para. 1GE six years, 1 April 2017, 1 April 2025 zero-emission rules) taken by calendar year" then
      hasOtherBoundary
    else true

set_option linter.unusedVariables false in
def family : Family :=
  { name := "5200 Vehicle excise duty: motorcycles, tricycles and light goods vehicles (2026-27)"
    covers := [.useOfGoods]
    run := fun args g prev => charges g }

/-! ## Guards covering all bands, boundaries, exemptions, and missing-attribute cases -/

def amt? (v : Vehicle) : Option Int :=
  match evalVehicle v with
  | some (.charge a _) => some (proRataAmount a v.months)
  | _ => none

-- Brief example: 50 cc petrol motorcycle first registered 2023 -> £27
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt? { kind := "motorcycle", engineCcm := 50, fuel := .petrol, firstRegYear := 2023 } == some 27
-- Motorcycle cylinder-capacity boundaries: 150, 151, 400, 401, 600, 601
#guard amt? { kind := "motorcycle", engineCcm := 150, fuel := .petrol, firstRegYear := 2023 } == some 27
#guard amt? { kind := "motorcycle", engineCcm := 151, fuel := .petrol, firstRegYear := 2023 } == some 59
#guard amt? { kind := "motorcycle", engineCcm := 400, fuel := .petrol, firstRegYear := 2023 } == some 59
#guard amt? { kind := "motorcycle", engineCcm := 401, fuel := .petrol, firstRegYear := 2023 } == some 90
#guard amt? { kind := "motorcycle", engineCcm := 600, fuel := .petrol, firstRegYear := 2023 } == some 90
#guard amt? { kind := "motorcycle", engineCcm := 601, fuel := .petrol, firstRegYear := 2023 } == some 125
-- Electric motorcycle (no engineCcm) -> £27
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt? { kind := "motorcycle", fuel := .electric, firstRegYear := 2024 } == some 27
-- Motorcycle over 450 kg unladen -> Part I general rate (£230 / £375)
#guard amt? { kind := "motorcycle", engineCcm := 1200, massKg := 500, fuel := .petrol, firstRegYear := 2023 } == some 230
#guard amt? { kind := "motorcycle", engineCcm := 1800, massKg := 500, fuel := .petrol, firstRegYear := 2023 } == some 375
-- Tricycle: <= 150 cc -> £27; > 150 cc -> £125; electric -> £27
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt? { kind := "tricycle", engineCcm := 150, fuel := .petrol, firstRegYear := 2023 } == some 27
#guard amt? { kind := "tricycle", engineCcm := 250, fuel := .petrol, firstRegYear := 2023 } == some 125
#guard amt? { kind := "motortricycle", fuel := .electric, firstRegYear := 2023 } == some 27
-- Historic motorcycle (< 1986) -> exempt
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalVehicle { kind := "motorcycle", engineCcm := 500, fuel := .petrol, firstRegYear := 1985 } == some (.exempt "VERA 1994 Sch. 2 para. 1A: historic vehicle constructed before 1 January 1986")
-- Pro-rata part year: 6 months of £90 -> £45
#guard amt? { kind := "motorcycle", engineCcm := 500, fuel := .petrol, firstRegYear := 2023, months := 6 } == some 45
-- Light goods vehicles (vans <= 3,500 kg):
-- Standard LGV (2023, petrol/diesel/electric) -> £360
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt? { kind := "van", fuel := .diesel, firstRegYear := 2023, massKg := 3000 } == some 360
#guard amt? { kind := "lgv", fuel := .electric, firstRegYear := 2024 } == some 360
-- Pre-1 March 2001 LGV -> Part I general rate (£230 <= 1,549 cc, £375 > 1,549 cc)
#guard amt? { kind := "van", engineCcm := 1549, fuel := .diesel, firstRegYear := 2000 } == some 230
#guard amt? { kind := "van", engineCcm := 1900, fuel := .diesel, firstRegYear := 2001, firstRegMonth := 2 } == some 375
#guard amt? { kind := "van", engineCcm := 1900, fuel := .diesel, firstRegYear := 2001, firstRegMonth := 3 } == some 360
-- Lower-emission vans (TC36 £140):
-- Para. 1K (2003-03 to 2006-12, Euro 4 -> £140; Euro 3 -> £360; missing euroClass -> missing)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt? { kind := "van", fuel := .diesel, firstRegYear := 2005, euroClass := 4 } == some 140
#guard amt? { kind := "van", fuel := .diesel, firstRegYear := 2005, euroClass := 3 } == some 360
#guard evalVehicle { kind := "van", fuel := .diesel, firstRegYear := 2005 } == some (.missing "euroClass")
-- Para. 1M (2009-2010 diesel Euro 5 -> £140; diesel Euro 4 -> £360; petrol -> £360)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt? { kind := "van", fuel := .diesel, firstRegYear := 2009, euroClass := 5 } == some 140
#guard amt? { kind := "van", fuel := .diesel, firstRegYear := 2009, euroClass := 4 } == some 360
#guard amt? { kind := "van", fuel := .petrol, firstRegYear := 2009 } == some 360
-- Para. 1N (2003-03 to 2006-12 or 2009-2010 electric -> £140)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt? { kind := "van", fuel := .electric, firstRegYear := 2005 } == some 140
#guard amt? { kind := "van", fuel := .electric, firstRegYear := 2010 } == some 140
-- HGV (> 3,500 kg) -> not handled by this family (none)
#guard evalVehicle { kind := "van", fuel := .diesel, firstRegYear := 2023, massKg := 4000 } == none
-- Car -> not handled by this family (none)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalVehicle { kind := "car", co2GKm := 120, fuel := .petrol, firstRegYear := 2023 } == none

end UkGlobal.Y2026.Req06VedNonCar
