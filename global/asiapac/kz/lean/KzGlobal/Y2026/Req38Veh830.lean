import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Kazakhstan 2026: Primary motor-vehicle registration fee (art. 615) and N3 truck-tractor suspension (art. 830)

Sources (in force 1 January 2026):
* Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII:
  - Russian official text: `https://old.adilet.zan.kz/rus/docs/K2500000214` (database as of 2026-11-17),
    held copy `global/y2026/workB/fetch/kz/tc2025.html.txt`
    (SHA-256 `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`).
  - Kazakh official text: `https://old.adilet.zan.kz/kaz/docs/K2500000214` (fetched 2026-12-04).
* Law of the Republic of Kazakhstan "On the Republican Budget for 2026–2028" (No. 239-VIII), art. 7(4):
  "месячный расчетный показатель – 4 325 тенге" (effective 1 January 2026),
  held copy `global/y2026/workB/fetch/kz/budget2026.html.txt`
  (SHA-256 `b908348730d8dbab186b6b93197038ce9bb0664a4b012ef1b9399d7f5805e6bd`).

## Provisions (tax year 2026, МРП = 4,325 KZT)
* **ст. 612 п. 1, п. 2 подп. 2), ст. 613 п. 1, ст. 614 п. 1**: one-off registration fee paid by
  persons and structural subdivisions of legal persons before filing state registration documents.
* **ст. 615 п. 1**: "Ставки регистрационных сборов определяются в размере, кратном месячному
  расчетному показателю (далее по тексту настоящей главы – МРП), действующему на дату уплаты таких сборов."
* **ст. 615 п. 3 строка 4** ("За первичную государственную регистрацию механических транспортных средств"):
  Note that art. 615 has only three paragraphs (п. 1, п. 2, п. 3); primary vehicle registration rates
  sit in row 4 of the table in п. 3:
  - **4.1** M1 electric (excl. hybrids; "транспортные средства категории М1 с электродвигателями, за исключением гибридных транспортных средств"):
    `< 2 yrs` 0.25 МРП (1,081 KZT), `2..3 yrs` 25 МРП (108,125 KZT), `>= 3 yrs` 250 МРП (1,081,250 KZT).
  - **4.2** M1 non-electric ("транспортные средства категории М1, за исключением транспортных средств с электродвигателями"):
    `< 2 yrs` 0.25 МРП (1,081 KZT), `2..3 yrs` 50 МРП (216,250 KZT), `>= 3 yrs` 500 МРП (2,162,500 KZT).
  - **4.3** M2, M3, N1, N2, N3 excl. truck tractors ("транспортные средства категории М2, М3, N1, N2, N3 (за исключением седельных тягачей)"):
    `< 2 yrs` 0.25 МРП (1,081 KZT), `2..3 yrs` 240 МРП (1,038,000 KZT), `3..5 yrs` 350 МРП (1,513,750 KZT), `>= 5 yrs` 2,500 МРП (10,812,500 KZT).
  - **4.4** N3 truck tractors ("транспортные средства категории N3 (седельные тягачи)"):
    `4.4.1` "до 2 лет, включая год выпуска" — **0.25 МРП** (1,081 KZT);
    `4.4.2` "от 2 до 3 лет, включая год выпуска" — **240 МРП** (1,038,000 KZT);
    `4.4.3` "от 3 до 7 лет, включая год выпуска" — **350 МРП** (1,513,750 KZT);
    `4.4.4` "от 7 лет и выше, включая год выпуска" — **2,500 МРП** (10,812,500 KZT).
* **ст. 830** ("Переходные положения по ставкам сбора за первичную государственную регистрацию механических транспортных средств"):
  "Установить, что до 1 января 2028 года в отношении транспортных средств категории N3 (седельные тягачи)
  возрастом до 7 лет, включая год выпуска, регистрируемых плательщиками, имеющими удостоверение допуска
  к осуществлению международных автомобильных перевозок грузов, ставки сбора за первичную государственную
  регистрацию механических транспортных средств, установленные пунктом 4 статьи 615 настоящего Кодекса,
  не применяются."
  - **Cross-reference discrepancy**: both the Russian ("пунктом 4 статьи 615") and Kazakh
    ("615-бабының 4-тармағында") official texts refer to a non-existent paragraph 4 of art. 615; the
    primary registration fee rates are in row 4 of the table in art. 615(3) (rows 4.1–4.4).
  - **Conditions**:
    1. Period before 1 January 2028 — modelled (always satisfied in tax year 2026).
    2. Vehicle category N3 truck tractor ("седельные тягачи") — modelled.
    3. Age under 7 years including year of manufacture ("возрастом до 7 лет, включая год выпуска") — modelled (`age < 7`).
    4. Payer holds an international road freight transport permit ("удостоверение допуска к осуществлению международных автомобильных перевозок грузов") — input flag `hasInternationalFreightPermit` (default `false`).
  - By default (`strictCitation = false`), the model applies the substantive suspension (0 KZT) for
    qualifying N3 truck tractors and records the art. 830 / art. 615(4) vs art. 615(3) row 4 text
    discrepancy in `unsupported`. When `strictCitation = true`, the literal text reading is applied
    (art. 830's reference to non-existent art. 615(4) does not suspend art. 615(3) row 4.4, so the
    ordinary art. 615(3) row 4.4 fee is charged).

## Inputs (all optional; read under `company` when `entity == company`, else top-level)
* `vehiclePrimaryRegistrations` (Array of objects): list of primary motor-vehicle registrations. Each element:
  - `category` (String): `"N3_tractor"` / `"N3Tractor"` / `"N3_truck_tractor"` (art. 615(3) row 4.4);
    `"M1_electric"` / `"M1Electric"` (row 4.1); `"M1"` / `"M1_hybrid"` (row 4.2);
    `"M2"`, `"M3"`, `"N1"`, `"N2"`, `"N3"`, `"N3_other"` (row 4.3).
    Also honours `isTruckTractor` (Bool) with `"N3"`, and `isElectric` / `isHybrid` (Bool) with `"M1"`.
  - `ageYears` (Int, optional): vehicle age in years inclusive of manufacture year (`< 2`, `2..3`, `3..5`/`3..7`, `>= 5`/`>= 7`).
  - `manufactureYear` (Int, optional): manufacture year; used as `pos (2026 - manufactureYear)` when `ageYears` is absent.
  - `count` (Int, default `1`): number of vehicles registered in this line item.
  - `hasInternationalFreightPermit` (Bool, optional): overrides parent-level flag for this item.
  - `strictCitation` (Bool, optional): overrides parent-level flag for this item.
* Flat single-item convenience fields (used only if `vehiclePrimaryRegistrations` is absent/empty):
  - `primaryRegCategory` (or `vehicleCategory`) (String): if non-empty, builds one item.
  - `primaryRegCount` (or `vehicleCount`) (Int, default `1`).
  - `vehicleAgeYears` (or `manufactureYear`) (Int, optional).
  - `isTruckTractor`, `isElectric`, `isHybrid` (Bool, default `false`).
* Shared flags (on `company` or top-level):
  - `hasInternationalFreightPermit` (Bool, default `false`; also checks `"internationalFreightPermit"` in `company.flags`).
  - `strictCitation` (Bool, default `false`): when `true`, applies the literal cross-reference reading of art. 830.

Family is silent when no primary vehicle registration inputs are provided.
-/

namespace KzGlobal.Y2026.Req38Veh830
open TaxKernel TaxKernel.Global

/-- 2026 Monthly Calculation Index (МРП), Law No. 239-VIII art. 7(4): 4,325 KZT. -/
def mrp26 : Int := 4325

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def scopeJson (g : CanonGlobal) : Lean.Json :=
  if g.entity == .company then cj g else g.raw

def has (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

/-- Vehicle category under Tax Code 2025 art. 615(3) row 4. -/
inductive VehCat where
  | m1Electric
  | m1Other
  | m2m3n1n2n3Other
  | n3Tractor
  deriving BEq, DecidableEq, Repr

def parseVehCat (catRaw : String) (isTractor isElectric isHybrid : Bool) : Option VehCat :=
  let c := catRaw.toLower
  if c == "n3_tractor" || c == "n3tractor" || c == "n3_truck_tractor" || c == "n3trucktractor" || c == "truck_tractor" then
    some .n3Tractor
  else if c == "n3" then
    if isTractor then some .n3Tractor else some .m2m3n1n2n3Other
  else if c == "m1_electric" || c == "m1electric" then
    if isHybrid then some .m1Other else some .m1Electric
  else if c == "m1_hybrid" || c == "m1hybrid" then
    some .m1Other
  else if c == "m1" then
    if isElectric && !isHybrid then some .m1Electric else some .m1Other
  else if ["m2", "m3", "n1", "n2", "n3_other", "n3other"].contains c then
    some .m2m3n1n2n3Other
  else
    none

def vehCatLabel : VehCat → String
  | .m1Electric => "M1 electric (excl. hybrids)"
  | .m1Other => "M1 (non-electric)"
  | .m2m3n1n2n3Other => "M2/M3/N1/N2/N3 (excl. truck tractors)"
  | .n3Tractor => "N3 (седельные тягачи / truck tractors)"

def vehCatRowRef : VehCat → String
  | .m1Electric => "4.1"
  | .m1Other => "4.2"
  | .m2m3n1n2n3Other => "4.3"
  | .n3Tractor => "4.4"

/-- Statutory rate in hundredths of МРП (e.g. 25 = 0.25 МРП, 35000 = 350 МРП) under art. 615(3) row 4. -/
def rateCentiMrp (cat : VehCat) (age : Int) : Int :=
  match cat with
  | .m1Electric =>
    if age < 2 then 25
    else if age < 3 then 2500
    else 25000
  | .m1Other =>
    if age < 2 then 25
    else if age < 3 then 5000
    else 50000
  | .m2m3n1n2n3Other =>
    if age < 2 then 25
    else if age < 3 then 24000
    else if age < 5 then 35000
    else 250000
  | .n3Tractor =>
    if age < 2 then 25
    else if age < 3 then 24000
    else if age < 7 then 35000
    else 250000

/-- Sub-row label under art. 615(3) row 4. -/
def ageSubRow (cat : VehCat) (age : Int) : String :=
  let pref := vehCatRowRef cat
  match cat with
  | .m1Electric | .m1Other =>
    if age < 2 then s!"{pref}.1 (до 2 лет)"
    else if age < 3 then s!"{pref}.2 (от 2 до 3 лет)"
    else s!"{pref}.3 (от 3 лет и выше)"
  | .m2m3n1n2n3Other =>
    if age < 2 then s!"{pref}.1 (до 2 лет)"
    else if age < 3 then s!"{pref}.2 (от 2 до 3 лет)"
    else if age < 5 then s!"{pref}.3 (от 3 до 5 лет)"
    else s!"{pref}.4 (от 5 лет и выше)"
  | .n3Tractor =>
    if age < 2 then s!"{pref}.1 (до 2 лет)"
    else if age < 3 then s!"{pref}.2 (от 2 до 3 лет)"
    else if age < 7 then s!"{pref}.3 (от 3 до 7 лет)"
    else s!"{pref}.4 (от 7 лет и выше)"

def rateMrpStr (c : Int) : String :=
  if c == 25 then "0,25" else s!"{c / 100}"

/-- Fee in KZT for a single vehicle at `c` hundredths of МРП (2026 МРП = 4,325 KZT). -/
def feePerVehicle (c : Int) : Int :=
  divR .halfUp (c * mrp26) 100

/-- Art. 830 eligibility: N3 truck tractor, age < 7 years incl. manufacture year, holder of international road freight permit, period before 1 Jan 2028 (2026). -/
def art830Eligible (cat : VehCat) (age : Int) (hasPermit : Bool) : Bool :=
  cat == .n3Tractor && age < 7 && hasPermit

structure RegItem where
  catRaw : String
  cat : Option VehCat
  age : Int
  count : Int
  hasPermit : Bool
  strictCitation : Bool

def defaultPermit (g : CanonGlobal) : Bool :=
  let s := scopeJson g
  TaxKernel.K.«hasInternationalFreightPermit».bool s
    || TaxKernel.K.«hasInternationalFreightPermit».bool g.raw
    || g.company.flags.contains "internationalFreightPermit"

def defaultStrictCitation (g : CanonGlobal) : Bool :=
  let s := scopeJson g
  TaxKernel.K.«strictCitation».bool s || TaxKernel.K.«strictCitation».bool g.raw

def itemAge (j : Lean.Json) : Int :=
  if TaxKernel.K.«ageYears».hasEntry j then pos (TaxKernel.K.«ageYears».int j)
  else if TaxKernel.K.«vehicleAgeYears».hasEntry j then pos (TaxKernel.K.«vehicleAgeYears».int j)
  else if TaxKernel.K.«manufactureYear».hasEntry j then pos (2026 - TaxKernel.K.«manufactureYear».int j)
  else 0

def itemCount (j : Lean.Json) : Int :=
  if TaxKernel.K.«count».hasEntry j then pos (TaxKernel.K.«count».int j)
  else if TaxKernel.K.«primaryRegCount».hasEntry j then pos (TaxKernel.K.«primaryRegCount».int j)
  else if TaxKernel.K.«vehicleCount».hasEntry j then pos (TaxKernel.K.«vehicleCount».int j)
  else 1

def parseRegObj (g : CanonGlobal) (j : Lean.Json) : RegItem :=
  let catRaw :=
    let a := TaxKernel.K.«category».str j
    if a != "" then a
    else let b := TaxKernel.K.«primaryRegCategory».str j
    if b != "" then b
    else TaxKernel.K.«vehicleCategory».str j
  let isTr := TaxKernel.K.«isTruckTractor».bool j
  let isEl := TaxKernel.K.«isElectric».bool j
  let isHy := TaxKernel.K.«isHybrid».bool j
  let permit := if TaxKernel.K.«hasInternationalFreightPermit».hasEntry j then TaxKernel.K.«hasInternationalFreightPermit».bool j else defaultPermit g
  let strict := if TaxKernel.K.«strictCitation».hasEntry j then TaxKernel.K.«strictCitation».bool j else defaultStrictCitation g
  { catRaw := catRaw,
    cat := parseVehCat catRaw isTr isEl isHy,
    age := itemAge j,
    count := itemCount j,
    hasPermit := permit,
    strictCitation := strict }

def regItems (g : CanonGlobal) : List RegItem :=
  let s := scopeJson g
  let arr :=
    let a := (TaxKernel.K.«vehiclePrimaryRegistrations».arr s).toList
    if !a.isEmpty then a else (TaxKernel.K.«vehiclePrimaryRegistrations».arr g.raw).toList
  if !arr.isEmpty then
    arr.map (parseRegObj g)
  else
    let flatCat :=
      let a := TaxKernel.K.«primaryRegCategory».str s
      if a != "" then a
      else let b := TaxKernel.K.«vehicleCategory».str s
      if b != "" then b
      else let c := TaxKernel.K.«primaryRegCategory».str g.raw
      if c != "" then c
      else TaxKernel.K.«vehicleCategory».str g.raw
    if flatCat == "" then []
    else
      let src := if TaxKernel.K.«primaryRegCategory».hasEntry s || TaxKernel.K.«vehicleCategory».hasEntry s then s else g.raw
      [parseRegObj g src]

def feeName : String := "Сбор за первичную государственную регистрацию механических транспортных средств"

def regCharges (g : CanonGlobal) : List Charge :=
  (regItems g).filterMap fun it =>
    if it.count <= 0 then none else
    it.cat.map fun cat =>
      let r := rateCentiMrp cat it.age
      let elig := art830Eligible cat it.age it.hasPermit
      let effRate := if elig && !it.strictCitation then 0 else r
      let sub := ageSubRow cat it.age
      let stat :=
        if elig && !it.strictCitation then
          s!"Налоговый кодекс 2025 ст. 830 (приостановление до 01.01.2028 для N3 седельных тягачей возрастом до 7 лет при наличии удостоверения допуска к международным автомобильным перевозкам грузов; текст ст. 830 ссылается на несуществующий п. 4 ст. 615 вместо стр. {sub} табл. п. 3 ст. 615; базовая ставка {rateMrpStr r} МРП не применяется)"
        else if elig && it.strictCitation then
          s!"Налоговый кодекс 2025 ст. 615 п. 1, п. 3 стр. {sub} ({rateMrpStr r} МРП, МРП 4 325); буквальное прочтение ст. 830 (ссылка на несуществующий п. 4 ст. 615 не отменяет стр. 4 табл. п. 3 ст. 615)"
        else
          s!"Налоговый кодекс 2025 ст. 612 п. 2 подп. 2), ст. 615 п. 1, п. 3 стр. {sub} ({rateMrpStr r} МРП, МРП 4 325)"
      charge .useOfGoods feeName it.count id (fun n => n * feePerVehicle effRate)
        (level := .local)
        (event := s!"{vehCatLabel cat}, age {it.age} yr")
        (statute := stat)

def family : Family :=
  { name := "5200 сбор за первичную государственную регистрацию транспортных средств (2026)",
    covers := [],
    run := fun _ g _ => regCharges g }

def unsupported (g : CanonGlobal) : List String :=
  (regItems g).filterMap fun it =>
    if it.count <= 0 then none else
    match it.cat with
    | none =>
      some s!"5200 первичная регистрация ТС: category '{it.catRaw}' not recognised under ст. 615 п. 3 стр. 4 (expected M1, M1_electric, M2, M3, N1, N2, N3, N3_tractor)"
    | some cat =>
      if art830Eligible cat it.age it.hasPermit then
        if !it.strictCitation then
          some "5200 первичная регистрация ТС (N3 седельные тягачи): ст. 830 suspension (0 KZT until 01.01.2028) applied substantively to ст. 615 п. 3 стр. 4.4; both official texts (RU 'пунктом 4 статьи 615', KZ '615-бабының 4-тармағында') cite a non-existent paragraph 4 of art. 615"
        else
          some "5200 первичная регистрация ТС (N3 седельные тягачи): strictCitation=true applied; under a literal reading, ст. 830 cites non-existent п. 4 ст. 615 (KZ 615-бабының 4-тармағында) rather than стр. 4 табл. п. 3 ст. 615, leaving full art. 615(3) row 4.4 rates in effect"
      else none

/-! ## Hand-checked statute guards (2026, МРП = 4,325 KZT) -/

-- art. 615(3) row 4.4 N3 truck tractors per vehicle:
-- < 2 yrs: 0.25 МРП = 1,081.25 -> 1,081 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard feePerVehicle (rateCentiMrp .n3Tractor 0) == 1081
#guard feePerVehicle (rateCentiMrp .n3Tractor 1) == 1081
-- 2..3 yrs: 240 МРП = 1,038,000 KZT
#guard feePerVehicle (rateCentiMrp .n3Tractor 2) == 1038000
-- 3..7 yrs: 350 МРП = 1,513,750 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard feePerVehicle (rateCentiMrp .n3Tractor 3) == 1513750
#guard feePerVehicle (rateCentiMrp .n3Tractor 6) == 1513750
-- >= 7 yrs: 2,500 МРП = 10,812,500 KZT
#guard feePerVehicle (rateCentiMrp .n3Tractor 7) == 10812500

-- art. 615(3) rows 4.1, 4.2, 4.3 per vehicle:
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard feePerVehicle (rateCentiMrp .m1Electric 2) == 108125
#guard feePerVehicle (rateCentiMrp .m1Electric 3) == 1081250
#guard feePerVehicle (rateCentiMrp .m1Other 2) == 216250
#guard feePerVehicle (rateCentiMrp .m1Other 3) == 2162500
#guard feePerVehicle (rateCentiMrp .m2m3n1n2n3Other 4) == 1513750
#guard feePerVehicle (rateCentiMrp .m2m3n1n2n3Other 5) == 10812500

-- art. 830 eligibility boundary: N3 tractor < 7 yrs with international freight permit
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard art830Eligible .n3Tractor 6 true == true
#guard art830Eligible .n3Tractor 7 true == false
#guard art830Eligible .n3Tractor 6 false == false
#guard art830Eligible .m2m3n1n2n3Other 6 true == false

end KzGlobal.Y2026.Req38Veh830
