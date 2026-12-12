import KzGlobal.Y2026.Subsoil
import TaxKernel.Keys

/-!
# Kazakhstan 2026: Stationary-Source Air Emission Fee Rate Tables (Tax Code 2025 No. 214-VIII art. 639(2)–(4), art. 640(2)–(6))

Model fix for job `mfx83` (Tax year 2026 only: wired into
`KzGlobal.Y2026.plan` (`KzGlobal/Y2026/Model.lean`); the 2025 model is unchanged.

## Official Statutory Sources (Eight Checks)
1. **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII** (in force 2026-01-01),
   official Russian text:
   - URL: `https://old.adilet.zan.kz/rus/docs/K2500000214`
   - Live HTML verified SHA-256: `9d235c2caeeac559ed6929e7e1acbc3a3ef6d1eba2dec5676831e30c0062a513`
   - Held official copy: `global/y2026/workB/fetch/kz/tc2025.html.txt`
   - Held copy SHA-256: `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`
2. **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII** (in force 2026-01-01),
   official Kazakh text:
   - URL: `https://old.adilet.zan.kz/kaz/docs/K2500000214`
   - Live HTML verified SHA-256: `8dc3417d66eac65fff0058d10952b49e4957abd77a6fce90fff7e693bac38945`
3. **Law of the Republic of Kazakhstan on the Republican Budget for 2026–2028 of 8 December 2025 No. 239-VIII**,
   art. 7(4) (2026 monthly calculation index, МРП / АЕК):
   - URL: `https://old.adilet.zan.kz/rus/docs/Z2500000239`
   - SHA-256: `aba0f107c0961015c62ae3fb736c4cf77906975cff37146558bb1ffb0dc5765f`
   - Operative text (art. 7(4)): «4) месячный расчетный показатель (далее – МРП) – 4 325 тенге;»
   - Year in force: **2026** (`mrp26 = 4325` KZT).

## Verbatim Statutory Provisions (Tax Code 2025 No. 214-VIII, in force 2026-01-01)
- **Art. 637(1)** (Payers):
  «Плательщиками платы являются операторы объектов I, II и III категорий, определенные в соответствии
  с Экологическим кодексом Республики Казахстан.»
- **Art. 637(3)** (Exemption for KFH special tax regime):
  «Не являются плательщиками платы налогоплательщики, применяющие специальный налоговый режим для
  крестьянских или фермерских хозяйств, по негативному воздействию на окружающую среду, возникающему
  в результате осуществления деятельности, на которую распространяется такой специальный налоговый режим.»
- **Art. 638** (Object of taxation):
  Actual volume of emissions of pollutants into the atmospheric air within permit norms/limits
  (Category I and II objects) or declared volume (Category III objects).
- **Art. 639(1)** (MRP basis):
  «Ставки платы определяются исходя из размера месячного расчетного показателя, установленного законом
  о республиканском бюджете и действующего на 1 января соответствующего финансового года (далее по тексту
  настоящей статьи – МРП).»
- **Art. 639(2)** (2026–2027 rates for Category I non-life-support; all-year rates for Categories II and III):
  «2. Ставки платы за выбросы загрязняющих веществ от стационарных источников для объектов I категории
  (за исключением объектов жизнеобеспечения) с 1 января 2026 года по 31 декабря 2027 года, а также для
  объектов II и III категорий составляют:»
  Row 14 (RU): «14. | Хром шестивалентный | 798»
  Row 14 (KK): «14. | Алты валентті хром | 798»
- **Art. 639(3)(1)** (2028–2030 rates for Category I non-life-support objects):
  «3. Ставки платы за выбросы загрязняющих веществ от стационарных источников для объектов I категории
  (за исключением объектов жизнеобеспечения) составляют:
  1) с 1 января 2028 года по 31 декабря 2030 года:»
  Row 14 (RU): «14. | Хром шестивалентный | 1 569»
  Row 14 (KK): «14. | Алты валентті хром | 1 569»
  (Note: every other row 1–13 and 15–16 in art. 639(3)(1) is 2× the art. 639(2) rate; row 14 is enacted
  in both Russian and Kazakh official texts as `1 569` МРП/tonne rather than `2 × 798 = 1 596` МРП/tonne,
  a difference of `27` МРП/tonne.)
- **Art. 639(3)(2)** (2031+ rates for Category I non-life-support objects):
  «2) с 1 января 2031 года:»
  Row 14 (RU): «14. | Хром шестивалентный | 2 394» (3 × 798)
  Row 14 (KK): «14. | Алты валентті хром | 2 394»
- **Art. 639(4)** (All-year rates for Category I life-support objects):
  «4. Ставки платы за выбросы загрязняющих веществ от стационарных источников для объектов I категории,
  относящихся к объектам жизнеобеспечения, составляют:»
  (Identical figures to art. 639(2); row 14 = `798` МРП/tonne.)
- **Art. 640(2)–(6)** (Coefficients for stationary-source air emissions):
  - Art. 640(2): `0` within norms/limits of a Complex Environmental Permit (КЭР).
  - Art. 640(3) (2026–2027): Top-50 Cat I life-support utilities `0.6`, other Top-50 Cat I `2.0`,
    non-Top-50 utilities (Cat I life-support / Cat II / Cat III) `0.3`, otherwise `1.0`.
  - Art. 640(4) (2028–2030): Top-50 Cat I life-support utilities `1.2`, other Top-50 Cat I `4.0`,
    non-Top-50 utilities (Cat I life-support / Cat II / Cat III) `0.3`, otherwise `1.0`.
  - Art. 640(5) (2031–2033): Top-50 Cat I life-support utilities `2.4`, other Top-50 Cat I `8.0`,
    non-Top-50 Cat I life-support utilities `0.6`, other non-Top-50 Cat I `2.0`,
    Cat II/III utilities `0.3`, otherwise `1.0`.
  - Art. 640(6) (2034+): Top-50 Cat I life-support utilities `2.4`, other Top-50 Cat I `8.0`,
    non-Top-50 Cat I life-support utilities `1.2`, other non-Top-50 Cat I `4.0`,
    Cat II/III utilities `0.3`, otherwise `1.0`.

## Statutory Conditions Checklist
1. Operator of Category I, II, or III object (art. 637(1)): **input** `envCategory` (`1` | `2` | `3` or
   `"I"` | `"II"` | `"III"`, default `1`; any other value yields 0 KZT).
2. KFH special tax regime exemption (art. 637(3)): **input flag** `envKfhExempt` / `kfhSpecialRegime` (0 KZT).
3. Actual volume within permit norms/limits or declared volume (art. 638): **modelled** via item quantities
   (`tonnes` or `kg`); above-limit administrative penalties under the Environmental Code are **not modelled**.
4. Rate period and life-support classification (art. 639(2)–(4)): **modelled** via `envRatePeriod`
   (`"2028-2030"` default, `"2026-2027"`, `"2031-2033"` / `"2031+"`, `"2034+"`) and `envLifeSupport`.
5. Complex Environmental Permit (КЭР) coefficient `0` within limits (art. 640(2)): **modelled** via
   `envComplexPermit` and `envWithinPermitLimits` (default `true`).
6. Top-50 and natural-monopoly utility / power-producer coefficients (art. 640(3)–(6)): **modelled** via
   `envTop50`, `envLifeSupport`, `envUtility`.
7. MRP value for future years (art. 639(1)): **input** `envMrp` (optional, defaults to 2026 MRP `4325` KZT;
   unsupported note emitted when a 2028+ schedule uses the default 2026 MRP).
8. Flares, mobile sources, wastewater, waste burial, sulphur, radioactive waste (art. 639(5)–(13), 640(7)):
   **not modelled** in this stationary-source air-emission module.

## Input Keys (read from `company`, falling back to top-level; booleans also in `company.flags`)
- Trigger keys (non-empty array of emission objects; does not collide with `envEmissions` handled by `Req71Env640`):
  - `envStationary2028` or `envStationaryEmissions`: array of objects, each with:
    - `pollutant` (String: `"SOx"`, `"NOx"`, `"dustAsh"`, `"lead"`, `"H2S"`, `"phenols"`, `"hydrocarbons"`,
      `"formaldehyde"`, `"CO"`, `"methane"`, `"soot"`, `"ironOxides"`, `"ammonia"`, `"chromium6"`
      [aliases `"hexavalentChromium"`, `"Cr6"`], `"copperOxides"`, `"benzapyrene"`) OR `row` (Int `1..16`)
    - `tonnes` (Int or Number) or `kg` (Int or Number; row 16 benz(a)pyrene is per kg)
- Context keys:
  - `envRatePeriod`: `"2028-2030"` (default), `"2026-2027"`, `"2031-2033"` (or `"2031+"`), `"2034+"`
  - `envCategory`: `1` (default), `2`, `3`, or `"I"`, `"II"`, `"III"` (other values = non-payer, 0 KZT)
  - `envLifeSupport`: Bool (default `false`)
  - `envUtility`: Bool (default `false`)
  - `envTop50`: Bool (default `false`)
  - `envComplexPermit`: Bool (default `false`)
  - `envWithinPermitLimits`: Bool (default `true`)
  - `envKfhExempt` / `kfhSpecialRegime`: Bool (default `false`)
  - `envMrp`: Int (optional; default `Subsoil.mrp26 = 4325` KZT)
-/

namespace KzGlobal.Y2026.Req83Env639
open TaxKernel TaxKernel.Global

/-- МРП on 1 January 2026: 4 325 KZT (Budget Law No. 239-VIII art. 7(4)). -/
def mrp26 : Int := Subsoil.mrp26

/-- Rate schedule period under Tax Code 2025 art. 639(2)–(4) and art. 640(3)–(6). -/
inductive RatePeriod
  | y2026_2027
  | y2028_2030
  | y2031_2033
  | y2034Plus
  deriving BEq, Repr

/-- Stationary-source air emission row (art. 639(2), (3)(1), (3)(2), (4)).
    Rates are in hundredths of МРП per tonne (rows 1–15) or per kg (row 16). -/
structure PollutantRow where
  row : Nat
  key : String
  nameRu : String
  perKg : Bool
  rate2026 : Int   -- art. 639(2) & (4)
  rate2028 : Int   -- art. 639(3)(1)
  rate2031 : Int   -- art. 639(3)(2)
  deriving BEq, Repr

/-- All 16 stationary-source rows verbatim from Tax Code 2025 No. 214-VIII art. 639(2), (3)(1), (3)(2), (4). -/
def stationaryRows : List PollutantRow :=
  [ { row := 1,  key := "SOx",          nameRu := "Оксиды серы (SOx)",         perKg := false, rate2026 := 2000,   rate2028 := 4000,    rate2031 := 6000 }
  , { row := 2,  key := "NOx",          nameRu := "Оксиды азота (NOx)",        perKg := false, rate2026 := 2000,   rate2028 := 4000,    rate2031 := 6000 }
  , { row := 3,  key := "dustAsh",      nameRu := "Пыль и зола",               perKg := false, rate2026 := 1000,   rate2028 := 2000,    rate2031 := 3000 }
  , { row := 4,  key := "lead",         nameRu := "Свинец и его соединения",   perKg := false, rate2026 := 398600, rate2028 := 797200,  rate2031 := 1195800 }
  , { row := 5,  key := "H2S",          nameRu := "Сероводород",               perKg := false, rate2026 := 12400,  rate2028 := 24800,   rate2031 := 37200 }
  , { row := 6,  key := "phenols",      nameRu := "Фенолы",                    perKg := false, rate2026 := 33200,  rate2028 := 66400,   rate2031 := 99600 }
  , { row := 7,  key := "hydrocarbons", nameRu := "Углеводороды",              perKg := false, rate2026 := 32,     rate2028 := 64,      rate2031 := 96 }
  , { row := 8,  key := "formaldehyde", nameRu := "Формальдегид",              perKg := false, rate2026 := 33200,  rate2028 := 66400,   rate2031 := 99600 }
  , { row := 9,  key := "CO",           nameRu := "Монооксид углерода",        perKg := false, rate2026 := 32,     rate2028 := 64,      rate2031 := 96 }
  , { row := 10, key := "methane",      nameRu := "Метан",                     perKg := false, rate2026 := 2,      rate2028 := 4,       rate2031 := 6 }
  , { row := 11, key := "soot",         nameRu := "Сажа",                      perKg := false, rate2026 := 2400,   rate2028 := 4800,    rate2031 := 7200 }
  , { row := 12, key := "ironOxides",   nameRu := "Окислы железа",             perKg := false, rate2026 := 3000,   rate2028 := 6000,    rate2031 := 9000 }
  , { row := 13, key := "ammonia",      nameRu := "Аммиак",                    perKg := false, rate2026 := 2400,   rate2028 := 4800,    rate2031 := 7200 }
  -- Row 14: enacted text (RU & KK) sets 798 (pt. 2/4), 1 569 (pt. 3(1), 2028–2030), 2 394 (pt. 3(2), 2031+).
  , { row := 14, key := "chromium6",    nameRu := "Хром шестивалентный",       perKg := false, rate2026 := 79800,  rate2028 := 156900,  rate2031 := 239400 }
  , { row := 15, key := "copperOxides", nameRu := "Окислы меди",               perKg := false, rate2026 := 59800,  rate2028 := 119600,  rate2031 := 179400 }
  , { row := 16, key := "benzapyrene",  nameRu := "Бенз(а)пирен",              perKg := true,  rate2026 := 99660,  rate2028 := 199320,  rate2031 := 298980 }
  ]

def lookupRowByNum (n : Nat) : Option PollutantRow :=
  stationaryRows.find? (·.row == n)

def canonicalKey (s : String) : String :=
  match s with
  | "SOx" | "sox" | "sulfurOxides" => "SOx"
  | "NOx" | "nox" | "nitrogenOxides" => "NOx"
  | "dustAsh" | "dust" | "ash" => "dustAsh"
  | "lead" | "Pb" => "lead"
  | "H2S" | "h2s" | "hydrogenSulfide" => "H2S"
  | "phenols" | "phenol" => "phenols"
  | "hydrocarbons" => "hydrocarbons"
  | "formaldehyde" => "formaldehyde"
  | "CO" | "co" | "carbonMonoxide" => "CO"
  | "methane" | "CH4" => "methane"
  | "soot" => "soot"
  | "ironOxides" => "ironOxides"
  | "ammonia" | "NH3" => "ammonia"
  | "chromium6" | "hexavalentChromium" | "Cr6" | "cr6" | "Cr(VI)" => "chromium6"
  | "copperOxides" => "copperOxides"
  | "benzapyrene" | "benzoapyrene" | "benz(a)pyrene" => "benzapyrene"
  | other => other

def lookupRowByKey (k : String) : Option PollutantRow :=
  let ck := canonicalKey k
  stationaryRows.find? (·.key == ck)

/-- Select rate (hundredths of МРП) and statutory sub-citation for a stationary-source row.
    Cat II/III always use art. 639(2); Cat I life-support always uses art. 639(4);
    Cat I non-life-support uses art. 639(2) (2026–2027), art. 639(3)(1) (2028–2030), or art. 639(3)(2) (2031+). -/
def selectRate (p : PollutantRow) (cat : Int) (lifeSupport : Bool) (period : RatePeriod) : Int × String :=
  if cat == 1 && lifeSupport then
    (p.rate2026, s!"ст. 639 п. 4 стр. {p.row}")
  else if cat == 2 || cat == 3 then
    (p.rate2026, s!"ст. 639 п. 2 стр. {p.row}")
  else
    match period with
    | .y2026_2027 => (p.rate2026, s!"ст. 639 п. 2 стр. {p.row}")
    | .y2028_2030 => (p.rate2028, s!"ст. 639 п. 3 подп. 1) стр. {p.row}")
    | .y2031_2033 => (p.rate2031, s!"ст. 639 п. 3 подп. 2) стр. {p.row}")
    | .y2034Plus  => (p.rate2031, s!"ст. 639 п. 3 подп. 2) стр. {p.row}")

/-- Art. 640(2)–(6) coefficient in hundredths for stationary-source air emissions. -/
def stationaryCoef (cat : Int) (lifeSupport utility top50 ker withinLimits : Bool) (period : RatePeriod) : Int × String :=
  if ker && withinLimits then
    (0, "ст. 640 п. 2")
  else
    match period with
    | .y2026_2027 =>
      if cat == 1 && top50 && lifeSupport && utility then (60, "ст. 640 п. 3")
      else if cat == 1 && top50 && !lifeSupport then (200, "ст. 640 п. 3")
      else if utility && (cat != 1 || lifeSupport) then (30, "ст. 640 п. 3")
      else (100, "ст. 640 п. 3")
    | .y2028_2030 =>
      if cat == 1 && top50 && lifeSupport && utility then (120, "ст. 640 п. 4")
      else if cat == 1 && top50 && !lifeSupport then (400, "ст. 640 п. 4")
      else if utility && (cat != 1 || lifeSupport) then (30, "ст. 640 п. 4")
      else (100, "ст. 640 п. 4")
    | .y2031_2033 =>
      if cat == 1 && top50 && lifeSupport && utility then (240, "ст. 640 п. 5")
      else if cat == 1 && top50 && !lifeSupport then (800, "ст. 640 п. 5")
      else if cat == 1 && !top50 && lifeSupport && utility then (60, "ст. 640 п. 5")
      else if cat == 1 && !top50 && !lifeSupport then (200, "ст. 640 п. 5")
      else if (cat == 2 || cat == 3) && utility then (30, "ст. 640 п. 5")
      else (100, "ст. 640 п. 5")
    | .y2034Plus =>
      if cat == 1 && top50 && lifeSupport && utility then (240, "ст. 640 п. 6")
      else if cat == 1 && top50 && !lifeSupport then (800, "ст. 640 п. 6")
      else if cat == 1 && !top50 && lifeSupport && utility then (120, "ст. 640 п. 6")
      else if cat == 1 && !top50 && !lifeSupport then (400, "ст. 640 п. 6")
      else if (cat == 2 || cat == 3) && utility then (30, "ст. 640 п. 6")
      else (100, "ст. 640 п. 6")

/-- Compute stationary-source air emission fee in KZT (half-up rounding, matching `Subsoil.envCharges`).
    `qKg` is quantity in kilograms; `rateHundredths` is hundredths of МРП per tonne (or per kg if `perKg`). -/
def computeFeeKzt (rateHundredths coefHundredths mrp qKg : Int) (perKg : Bool) : Int :=
  if qKg <= 0 || rateHundredths <= 0 || coefHundredths <= 0 || mrp <= 0 then 0
  else
    let per : Int := if perKg then 1 else 1000
    divR .halfUp (coefHundredths * rateHundredths * mrp * qKg) (100 * 100 * per)

private def pos (x : Int) : Int := if x > 0 then x else 0

private def jsonObjVal? (g : CanonGlobal) (k : String) : Option Lean.Json :=
  match (Subsoil.cj g).getObjVal? k with
  | .ok v => some v
  | .error _ =>
    match g.raw.getObjVal? k with
    | .ok v => some v
    | .error _ => none

private def jsonToInt? (j : Lean.Json) : Option Int :=
  match j.getInt? with
  | .ok n => some n
  | .error _ =>
    match j.getNum? with
    | .ok n => some (divR .halfUp n.mantissa (10 ^ n.exponent))
    | .error _ => none

private def jsonToScaledInt? (j : Lean.Json) (scale : Int) : Option Int :=
  match j.getInt? with
  | .ok n => some (n * scale)
  | .error _ =>
    match j.getNum? with
    | .ok n => some (divR .halfUp (n.mantissa * scale) (10 ^ n.exponent))
    | .error _ => none

private def readInt? (g : CanonGlobal) (k : String) : Option Int :=
  (jsonObjVal? g k).bind jsonToInt?

private def readStr (g : CanonGlobal) (k : String) : String :=
  match jsonObjVal? g k with
  | some j =>
    match j.getStr? with
    | .ok s => s
    | .error _ => ""
  | none => ""

private def readBool (g : CanonGlobal) (k : String) (defaultVal : Bool := false) : Bool :=
  match jsonObjVal? g k with
  | some j =>
    match j.getBool? with
    | .ok b => b
    | .error _ => if g.company.flags.contains k then true else defaultVal
  | none =>
    if g.company.flags.contains k then true else defaultVal

private def readArr (g : CanonGlobal) (k : String) : List Lean.Json :=
  match jsonObjVal? g k with
  | some j =>
    match j.getArr? with
    | .ok a => a.toList
    | .error _ => []
  | none => []

private def readStationaryItems (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then []
  else
    let a := readArr g "envStationary2028"
    if !a.isEmpty then a else readArr g "envStationaryEmissions"

private def readCategory (g : CanonGlobal) : Int :=
  match jsonObjVal? g "envCategory" with
  | some j =>
    match jsonToInt? j with
    | some n => n
    | none =>
      match j.getStr? with
      | .ok "I" | .ok "1" => 1
      | .ok "II" | .ok "2" => 2
      | .ok "III" | .ok "3" => 3
      | .ok "IV" | .ok "4" => 4
      | _ => 1
  | none => 1

private def readPeriod (g : CanonGlobal) : RatePeriod :=
  match readStr g "envRatePeriod" with
  | "2026-2027" | "2026" | "2027" => .y2026_2027
  | "2028-2030" | "2028" | "2029" | "2030" | "" => .y2028_2030
  | "2031-2033" | "2031+" | "2031" | "2032" | "2033" => .y2031_2033
  | "2034+" | "2034" => .y2034Plus
  | _ => .y2028_2030

private def itemRow? (j : Lean.Json) : Option PollutantRow :=
  match j.getObjVal? TaxKernel.K.«row».name with
  | .ok v =>
    match jsonToInt? v with
    | some n => if n > 0 then lookupRowByNum n.toNat else none
    | none => none
  | .error _ =>
    match j.getObjVal? TaxKernel.K.«pollutant».name with
    | .ok v =>
      match v.getStr? with
      | .ok s => lookupRowByKey s
      | .error _ => none
    | .error _ => none

private def itemKg (j : Lean.Json) : Int :=
  match j.getObjVal? TaxKernel.K.«kg».name with
  | .ok v => pos ((jsonToInt? v).getD 0)
  | .error _ =>
    match j.getObjVal? TaxKernel.K.«tonnes».name with
    | .ok v => pos ((jsonToScaledInt? v 1000).getD 0)
    | .error _ => 0

def envStationaryCharges (g : CanonGlobal) : List Charge :=
  let items := readStationaryItems g
  if items.isEmpty then []
  else
    let cat := readCategory g
    let kfhExempt := readBool g "envKfhExempt" false || readBool g "kfhSpecialRegime" false
    -- Art. 637(1): only Category I, II, III operators are payers; art. 637(3): KFH special regime exempt.
    if kfhExempt || (cat != 1 && cat != 2 && cat != 3) then []
    else
      let period := readPeriod g
      let lifeSupport := readBool g "envLifeSupport" false
      let utility := readBool g "envUtility" false
      let top50 := readBool g "envTop50" false
      let ker := readBool g "envComplexPermit" false
      let withinLimits := readBool g "envWithinPermitLimits" true
      let mrp :=
        match readInt? g "envMrp" with
        | some m => if m > 0 then m else mrp26
        | none => mrp26
      let (coef, coefCite) := stationaryCoef cat lifeSupport utility top50 ker withinLimits period
      items.filterMap fun j =>
        (itemRow? j).map fun p =>
          let qKg := itemKg j
          let (rateH, rateCite) := selectRate p cat lifeSupport period
          let unitRu := if p.perKg then "кг" else "тонну"
          let fee := computeFeeKzt rateH coef mrp qKg p.perKg
          charge .useOfGoods Subsoil.envName qKg id (fun _ => fee)
            (event := s!"stationary air {p.key} (row {p.row})")
            (statute := s!"Налоговый кодекс 2025 ст. 637–638, {rateCite} ({rateH} сотых МРП за {unitRu}, МРП {mrp}), {coefCite} (коэффициент {coef} сотых)")

def family : Family :=
  { name := "5200 плата за выбросы от стационарных источников (2026: таблицы ставок ст. 639 п. 2–4, в т.ч. 2028–2030 стр. 14)",
    covers := [],
    run := fun _ g _ => envStationaryCharges g }

def unsupported (g : CanonGlobal) : List String :=
  let items := readStationaryItems g
  if items.isEmpty then []
  else
    let period := readPeriod g
    let hasExplicitMrp := (readInt? g "envMrp").isSome
    let mrpNote :=
      if period != .y2026_2027 && !hasExplicitMrp then
        ["5200 плата за эмиссии (ст. 639 п. 1, п. 3): 2028+ rate schedule computed using 2026 МРП = 4 325 KZT (Budget Law No. 239-VIII art. 7(4)) because future republican budget МРП is not yet enacted; pass envMrp to specify a projected МРП"]
      else []
    let unknownCount := (items.filter fun j => (itemRow? j).isNone).length
    let unknownNote :=
      if unknownCount > 0 then
        [s!"5200 плата за эмиссии (ст. 639 п. 2–4): {unknownCount} item(s) did not match stationary-source rows 1–16"]
      else []
    mrpNote ++ unknownNote

/-! ## Checks (hand figures from Tax Code 2025 No. 214-VIII art. 639–640) -/

-- Row 14 (chromium6 / Хром шестивалентный / Алты валентті хром): enacted rates
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lookupRowByNum 14).map (·.rate2026) == some 79800
#guard (lookupRowByNum 14).map (·.rate2028) == some 156900
#guard (lookupRowByNum 14).map (·.rate2031) == some 239400
#guard (lookupRowByKey "chromium6").map (·.row) == some 14
#guard (lookupRowByKey "hexavalentChromium").map (·.row) == some 14

-- Difference between doubled 2026 rate (2 × 798 = 1596) and enacted 2028–2030 row 14 rate (1569) = 27 MRP/tonne
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (2 * 79800 - 156900) == 2700

-- Hand figure: 1 tonne chromium6, 2028–2030, Cat I non-life-support, coeff 1.0, MRP 4325
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeKzt 156900 100 4325 1000 false == 6785925
-- Hand figure: same with Top-50 coeff 4.0 (art. 640(4))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeKzt 156900 400 4325 1000 false == 27143700
-- Hand figure: Cat I life-support or Cat II/III (art. 639(4)/(2) rate 798, coeff 1.0)
#guard computeFeeKzt 79800 100 4325 1000 false == 3451350
-- Hand figure: 2031–2033 Cat I non-life-support non-Top-50 (art. 639(3)(2) rate 2394, art. 640(5) coeff 2.0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeKzt 239400 200 4325 1000 false == 20708100
-- Hand figure: row 16 benzapyrene, 1 kg, 2028–2030, Cat I, coeff 1.0
#guard computeFeeKzt 199320 100 4325 1 true == 8620590
-- Hand figure: row 1 SOx, 10 tonnes, 2028–2030, Cat I, coeff 1.0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeKzt 4000 100 4325 10000 false == 1730000
-- Hand figure: KER within limits (art. 640(2)) -> coeff 0
#guard (stationaryCoef 1 false false true true true .y2028_2030).1 == 0
-- Hand figure: Cat I non-life-support Top-50 in 2028–2030 -> coeff 400 (4.0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stationaryCoef 1 false false true false true .y2028_2030).1 == 400

end KzGlobal.Y2026.Req83Env639
