import KzGlobal.Y2026.Subsoil
import TaxKernel.Keys

/-!
# Kazakhstan 2026: Wastewater Discharge Environmental Fee Rate Tables (Tax Code 2025 No. 214-VIII art. 639(7)–(9), art. 640(2)–(6))

Model fix for job `mfx93` (Tax year 2026 only: wired into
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
   - Extracted text SHA-256: `770b021760eb5beb67e7d130860c207fafb3c8c5ee19ab00e72ba28635f93500`
   - Operative text (art. 7(4)): «4) месячный расчетный показатель – 4 325 тенге;»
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
  Actual volume of wastewater discharges of pollutants within permit norms/limits
  (Category I and II objects) or declared volume (Category III objects).
- **Art. 639(1)** (MRP basis):
  «Ставки платы определяются исходя из размера месячного расчетного показателя, установленного законом
  о республиканском бюджете и действующего на 1 января соответствующего финансового года (далее по тексту
  настоящей статьи – МРП).»
- **Art. 639(7)** (2026–2027 rates for Category I non-life-support; all-year rates for Categories II and III):
  «7. Ставки платы за сбросы загрязняющих веществ объектов первой категории, за исключением объектов
  жизнеобеспечения первой категории с 1 января 2026 года до 1 января 2028 года и объектов второй,
  третьей категорий, составляют:»
  Row 9 (RU): «9. | Сульфаты (анион) | 0,8»
  Row 9 (KK): «9. | Сульфаттар (анион) | 0,8»
- **Art. 639(8)(1)** (2028–2030 rates for Category I non-life-support objects):
  «8. Ставки платы за сбросы загрязняющих веществ объектов первой категории, за исключением объектов
  жизнеобеспечения первой категории, составляют:
  1) с 1 января 2028 года до 1 января 2031 года»
  Row 9 (RU): «9. | Сульфаты (анион) | 0,16»
  Row 9 (KK): «9. | Сульфаттар (анион) | 0,16»
  (Note: every other row 1–8 and 10–13 in art. 639(8)(1) is 2× the art. 639(7) rate; row 9 is enacted
  in both Russian and Kazakh official texts as `0,16` МРП/tonne rather than `2 × 0,8 = 1,60` МРП/tonne,
  a difference of `1,44` МРП/tonne.)
- **Art. 639(8)(2)** (2031+ rates for Category I non-life-support objects):
  «2) с 1 января 2031 года:»
  Row 9 (RU): «9. | Сульфаты (анион) | 0,24»
  Row 9 (KK): «9. | Сульфаттар (анион) | 0,24»
  (Note: every other row 1–8 and 10–13 in art. 639(8)(2) is 3× the art. 639(7) rate; row 9 is enacted
  in both Russian and Kazakh official texts as `0,24` МРП/tonne rather than `3 × 0,8 = 2,40` МРП/tonne,
  a difference of `2,16` МРП/tonne.)
- **Art. 639(9)** (All-year rates for Category I life-support objects):
  «9. Ставки платы за сбросы загрязняющих веществ для объектов жизнеобеспечения первой категории составляют:»
  (Identical figures to art. 639(7); row 9 = `0,8` МРП/tonne.)
- **Art. 640(2)–(6)** (Coefficients for wastewater discharges, within permit norms/limits or declaration):
  - Art. 640(2): `0` within norms of a Complex Environmental Permit (КЭР) for art. 639(7), (8), (9).
  - Art. 640(3) (2026–2027): Top-50 Cat I life-support utilities `0,86` (pt. 9); other Top-50 Cat I `2` (pt. 7);
    non-Top-50 Cat I life-support utilities `0,43` (pt. 9); otherwise `1`.
  - Art. 640(4) (2028–2030): Top-50 Cat I life-support utilities `1,72` (pt. 9); other Top-50 Cat I `4` (pt. 8(1));
    non-Top-50 Cat I utilities `0,43` (pt. 8(1) and pt. 9); otherwise `1`.
  - Art. 640(5) (2031–2033): Top-50 Cat I life-support utilities `3,44` (pt. 9); other Top-50 Cat I `8` (pt. 8(2));
    non-Top-50 Cat I life-support utilities `0,86` (pt. 9); other non-Top-50 Cat I `2` (pt. 8(2));
    Cat II/III utilities `0,43` (pt. 7); otherwise `1`.
  - Art. 640(6) (2034–2036, «С 1 января 2034 года до 1 января 2037 года»):
    Top-50 Cat I life-support utilities `3,44` (pt. 9); other Top-50 Cat I `8` (pt. 8(2));
    non-Top-50 Cat I life-support utilities `0,72` (pt. 9, verbatim in RU and KK);
    other non-Top-50 Cat I `4` (pt. 8(2)); Cat II/III utilities `0,43` (pt. 7); otherwise `1`.
  - From 1 January 2037 (`2037+`): art. 640(6) expires (`1` unless КЭР `0`); base tables art. 639(8)(2),
    639(9), 639(7) continue in force.

## Statutory Conditions Checklist
1. Operator of Category I, II, or III object (art. 637(1)): **input** `envCategory` (`1` | `2` | `3` or
   `"I"` | `"II"` | `"III"`, default `1`; any other value yields 0 KZT).
2. KFH special tax regime exemption (art. 637(3)): **input flag** `envKfhExempt` / `kfhSpecialRegime` (0 KZT).
3. Actual volume within permit norms/limits or declared volume (art. 638, 640(2)–(6)): **modelled** via
   item quantities (`tonnes` or `kg`) and `envWithinPermitLimits` (default `true`); above-limit
   administrative penalties under the Environmental Code are **not modelled** (unsupported note emitted
   when `envWithinPermitLimits` is `false`).
4. Category I life-support object classification (art. 639(9)): **input flag** `envLifeSupport` (default `false`).
5. Rate period (art. 639(7)–(8), 640(3)–(6)): **input** `envRatePeriod` (`"2026-2027"`, `"2028-2030"` default,
   `"2031-2033"`, `"2034-2036"`, `"2037+"`).
6. Special payer coefficients under art. 640(2)–(6): **input flags** `envComplexPermit`, `envTop50`,
   `envUtility`, `envWithinPermitLimits` (all modelled).
7. MRP value for future years (art. 639(1)): **input** `envMrp` (optional, defaults to 2026 MRP `4325` KZT;
   unsupported note emitted when a 2028+ schedule uses the default 2026 MRP).
8. Stationary air emissions, flares, mobile sources, waste burial, sulphur, radioactive waste
   (art. 639(2)–(6), (10)–(13), 640(7)): **not modelled** in this wastewater discharge module
   (stationary air emissions are handled by `Req83Env639`).

## Input Keys (read from `company`, falling back to top-level; booleans also in `company.flags`)
- Trigger keys (non-empty array of discharge objects; does not collide with `envEmissions` in `Req71Env640`
  or `envStationary2028`/`envStationaryEmissions` in `Req83Env639`):
  - `envWastewater2028` or `envWastewaterDischarges`: array of objects, each with:
    - `pollutant` (String: `"nitrites"`, `"zinc"`, `"copper"`, `"bod"`, `"ammoniumSalt"`, `"oilProducts"`,
      `"nitrates"`, `"totalIron"`, `"sulfates"` [aliases `"sulphates"`, `"SO4"`, `"sulfateAnion"`],
      `"suspendedSolids"`, `"surfactants"`, `"chlorides"`, `"aluminum"`) OR `row` (Int `1..13`)
    - `tonnes` (Int or Number) or `kg` (Int or Number)
- Context keys:
  - `envRatePeriod`: `"2028-2030"` (default), `"2026-2027"`, `"2031-2033"` (or `"2031+"`),
    `"2034-2036"` (or `"2034+"`), `"2037+"`
  - `envCategory`: `1` (default), `2`, `3`, or `"I"`, `"II"`, `"III"` (other values = non-payer, 0 KZT)
  - `envLifeSupport`: Bool (default `false`)
  - `envUtility`: Bool (default `false`)
  - `envTop50`: Bool (default `false`)
  - `envComplexPermit`: Bool (default `false`)
  - `envWithinPermitLimits`: Bool (default `true`)
  - `envKfhExempt` / `kfhSpecialRegime`: Bool (default `false`)
  - `envMrp`: Int (optional; default `Subsoil.mrp26 = 4325` KZT)
-/

namespace KzGlobal.Y2026.Req93Env639Water
open TaxKernel TaxKernel.Global

/-- МРП on 1 January 2026: 4 325 KZT (Budget Law No. 239-VIII art. 7(4)). -/
def mrp26 : Int := Subsoil.mrp26

/-- Rate schedule period under Tax Code 2025 art. 639(7)–(9) and art. 640(3)–(6). -/
inductive RatePeriod
  | y2026_2027
  | y2028_2030
  | y2031_2033
  | y2034_2036
  | y2037Plus
  deriving BEq, Repr

/-- Wastewater discharge pollutant row (art. 639(7), (8)(1), (8)(2), (9)).
    Rates are in hundredths of МРП per tonne (e.g. `80` = 0.80 МРП/t, `16` = 0.16 МРП/t). -/
structure WastewaterRow where
  row : Nat
  key : String
  nameRu : String
  rate2026 : Int   -- art. 639(7) & (9)
  rate2028 : Int   -- art. 639(8)(1)
  rate2031 : Int   -- art. 639(8)(2)
  deriving BEq, Repr

/-- All 13 wastewater discharge rows verbatim from Tax Code 2025 No. 214-VIII art. 639(7), (8)(1), (8)(2), (9). -/
def wastewaterRows : List WastewaterRow :=
  [ { row := 1,  key := "nitrites",        nameRu := "Нитриты",                                      rate2026 := 134000,  rate2028 := 268000,  rate2031 := 402000 }
  , { row := 2,  key := "zinc",            nameRu := "Цинк",                                         rate2026 := 268000,  rate2028 := 536000,  rate2031 := 804000 }
  , { row := 3,  key := "copper",          nameRu := "Медь",                                         rate2026 := 2680400, rate2028 := 5360800, rate2031 := 8041200 }
  , { row := 4,  key := "bod",             nameRu := "Биологическое потребление кислорода",          rate2026 := 800,     rate2028 := 1600,    rate2031 := 2400 }
  , { row := 5,  key := "ammoniumSalt",    nameRu := "Аммоний солевой",                              rate2026 := 6800,    rate2028 := 13600,   rate2031 := 20400 }
  , { row := 6,  key := "oilProducts",     nameRu := "Нефтепродукты",                                rate2026 := 53600,   rate2028 := 107200,  rate2031 := 160800 }
  , { row := 7,  key := "nitrates",        nameRu := "Нитраты",                                      rate2026 := 200,     rate2028 := 400,     rate2031 := 600 }
  , { row := 8,  key := "totalIron",       nameRu := "Железо общее",                                 rate2026 := 26800,   rate2028 := 53600,   rate2031 := 80400 }
  -- Row 9: enacted text (RU & KK) sets 0,8 (pt. 7/9), 0,16 (pt. 8(1), 2028–2030), 0,24 (pt. 8(2), 2031+).
  , { row := 9,  key := "sulfates",        nameRu := "Сульфаты (анион)",                             rate2026 := 80,      rate2028 := 16,      rate2031 := 24 }
  , { row := 10, key := "suspendedSolids", nameRu := "Взвешенные вещества",                          rate2026 := 200,     rate2028 := 400,     rate2031 := 600 }
  , { row := 11, key := "surfactants",     nameRu := "Синтетические поверхностно-активные вещества", rate2026 := 5400,    rate2028 := 10800,   rate2031 := 16200 }
  , { row := 12, key := "chlorides",       nameRu := "Хлориды (анион)",                              rate2026 := 20,      rate2028 := 40,      rate2031 := 60 }
  , { row := 13, key := "aluminum",        nameRu := "Алюминий",                                     rate2026 := 5400,    rate2028 := 10800,   rate2031 := 16200 }
  ]

def lookupRowByNum (n : Nat) : Option WastewaterRow :=
  wastewaterRows.find? (·.row == n)

def canonicalKey (s : String) : String :=
  match s with
  | "nitrites" | "NO2" => "nitrites"
  | "zinc" | "Zn" => "zinc"
  | "copper" | "Cu" => "copper"
  | "bod" | "BOD" | "biologicalOxygenDemand" => "bod"
  | "ammoniumSalt" | "ammonium" | "NH4" => "ammoniumSalt"
  | "oilProducts" | "petroleumProducts" | "oil" => "oilProducts"
  | "nitrates" | "NO3" => "nitrates"
  | "totalIron" | "iron" | "Fe" => "totalIron"
  | "sulfates" | "sulphates" | "sulfate" | "sulphate" | "sulfateAnion" | "SO4" => "sulfates"
  | "suspendedSolids" | "TSS" => "suspendedSolids"
  | "surfactants" | "syntheticSurfactants" | "SPAV" => "surfactants"
  | "chlorides" | "chloride" | "chlorideAnion" | "Cl" => "chlorides"
  | "aluminum" | "aluminium" | "Al" => "aluminum"
  | other => other

def lookupRowByKey (k : String) : Option WastewaterRow :=
  let ck := canonicalKey k
  wastewaterRows.find? (·.key == ck)

/-- Select rate (hundredths of МРП per tonne) and statutory sub-citation for a wastewater discharge row.
    Cat II/III always use art. 639(7); Cat I life-support always uses art. 639(9);
    Cat I non-life-support uses art. 639(7) (2026–2027), art. 639(8)(1) (2028–2030), or art. 639(8)(2) (2031+). -/
def selectRate (p : WastewaterRow) (cat : Int) (lifeSupport : Bool) (period : RatePeriod) : Int × String :=
  if cat == 1 && lifeSupport then
    (p.rate2026, s!"ст. 639 п. 9 стр. {p.row}")
  else if cat == 2 || cat == 3 then
    (p.rate2026, s!"ст. 639 п. 7 стр. {p.row}")
  else
    match period with
    | .y2026_2027 => (p.rate2026, s!"ст. 639 п. 7 стр. {p.row}")
    | .y2028_2030 => (p.rate2028, s!"ст. 639 п. 8 подп. 1) стр. {p.row}")
    | .y2031_2033 => (p.rate2031, s!"ст. 639 п. 8 подп. 2) стр. {p.row}")
    | .y2034_2036 => (p.rate2031, s!"ст. 639 п. 8 подп. 2) стр. {p.row}")
    | .y2037Plus  => (p.rate2031, s!"ст. 639 п. 8 подп. 2) стр. {p.row}")

/-- Art. 640(2)–(6) coefficient in hundredths for wastewater discharges within permit norms/limits.
    If `!withinLimits`, neither art. 640(2) nor art. 640(3)–(6) coefficients apply (returns 100). -/
def wastewaterCoef (cat : Int) (lifeSupport utility top50 ker withinLimits : Bool) (period : RatePeriod) : Int × String :=
  if !withinLimits then
    (100, "ст. 640 (вне нормативов/лимитов)")
  else if ker then
    (0, "ст. 640 п. 2")
  else
    match period with
    | .y2026_2027 =>
      if cat == 1 && top50 && lifeSupport && utility then (86, "ст. 640 п. 3 подп. 1)")
      else if cat == 1 && top50 && !lifeSupport then (200, "ст. 640 п. 3 подп. 1)")
      else if cat == 1 && !top50 && lifeSupport && utility then (43, "ст. 640 п. 3 подп. 2)")
      else (100, "ст. 640 п. 3")
    | .y2028_2030 =>
      if cat == 1 && top50 && lifeSupport && utility then (172, "ст. 640 п. 4 подп. 1)")
      else if cat == 1 && top50 && !lifeSupport then (400, "ст. 640 п. 4 подп. 1)")
      -- Art. 640(4)(2): 0,43 applies expressly to BOTH art. 639(8)(1) and art. 639(9) for non-Top-50 Cat I utilities.
      else if cat == 1 && !top50 && utility then (43, "ст. 640 п. 4 подп. 2)")
      else (100, "ст. 640 п. 4")
    | .y2031_2033 =>
      if cat == 1 && top50 && lifeSupport && utility then (344, "ст. 640 п. 5 подп. 1)")
      else if cat == 1 && top50 && !lifeSupport then (800, "ст. 640 п. 5 подп. 1)")
      else if cat == 1 && !top50 && lifeSupport && utility then (86, "ст. 640 п. 5 подп. 2)")
      else if cat == 1 && !top50 && !lifeSupport then (200, "ст. 640 п. 5 подп. 2)")
      else if (cat == 2 || cat == 3) && utility then (43, "ст. 640 п. 5 подп. 3)")
      else (100, "ст. 640 п. 5")
    | .y2034_2036 =>
      if cat == 1 && top50 && lifeSupport && utility then (344, "ст. 640 п. 6 подп. 1)")
      else if cat == 1 && top50 && !lifeSupport then (800, "ст. 640 п. 6 подп. 1)")
      -- Art. 640(6)(2): enacted verbatim as `0,72` in both RU and KK texts for art. 639(9).
      else if cat == 1 && !top50 && lifeSupport && utility then (72, "ст. 640 п. 6 подп. 2)")
      else if cat == 1 && !top50 && !lifeSupport then (400, "ст. 640 п. 6 подп. 2)")
      else if (cat == 2 || cat == 3) && utility then (43, "ст. 640 п. 6 подп. 3)")
      else (100, "ст. 640 п. 6")
    | .y2037Plus =>
      (100, "ст. 640 (после 1 января 2037 года)")

/-- Compute wastewater discharge fee in KZT (half-up rounding, matching `Subsoil.envCharges`).
    `qKg` is quantity in kilograms; `rateHundredths` is hundredths of МРП per tonne. -/
def computeFeeKzt (rateHundredths coefHundredths mrp qKg : Int) : Int :=
  if qKg <= 0 || rateHundredths <= 0 || coefHundredths <= 0 || mrp <= 0 then 0
  else
    divR .halfUp (coefHundredths * rateHundredths * mrp * qKg) (100 * 100 * 1000)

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

private def readWastewaterItems (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then []
  else
    let a := readArr g "envWastewater2028"
    if !a.isEmpty then a else readArr g "envWastewaterDischarges"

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
  | "2034-2036" | "2034+" | "2034" | "2035" | "2036" => .y2034_2036
  | "2037+" | "2037" => .y2037Plus
  | _ => .y2028_2030

private def itemRow? (j : Lean.Json) : Option WastewaterRow :=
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

def envWastewaterCharges (g : CanonGlobal) : List Charge :=
  let items := readWastewaterItems g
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
      let (coef, coefCite) := wastewaterCoef cat lifeSupport utility top50 ker withinLimits period
      items.filterMap fun j =>
        (itemRow? j).map fun p =>
          let qKg := itemKg j
          let (rateH, rateCite) := selectRate p cat lifeSupport period
          let fee := computeFeeKzt rateH coef mrp qKg
          charge .useOfGoods Subsoil.envName qKg id (fun _ => fee)
            (event := s!"wastewater {p.key} (row {p.row})")
            (statute := s!"Налоговый кодекс 2025 ст. 637–638, {rateCite} ({rateH} сотых МРП за тонну, МРП {mrp}), {coefCite} (коэффициент {coef} сотых)")

def family : Family :=
  { name := "5200 плата за сбросы загрязняющих веществ (2026: таблицы ставок ст. 639 п. 7–9, в т.ч. 2028+ стр. 9)",
    covers := [],
    run := fun _ g _ => envWastewaterCharges g }

def unsupported (g : CanonGlobal) : List String :=
  let items := readWastewaterItems g
  if items.isEmpty then []
  else
    let period := readPeriod g
    let hasExplicitMrp := (readInt? g "envMrp").isSome
    let withinLimits := readBool g "envWithinPermitLimits" true
    let mrpNote :=
      if period != .y2026_2027 && !hasExplicitMrp then
        ["5200 плата за сбросы (ст. 639 п. 1, п. 8): 2028+ rate schedule computed using 2026 МРП = 4 325 KZT (Budget Law No. 239-VIII art. 7(4)) because future republican budget МРП is not yet enacted; pass envMrp to specify a projected МРП"]
      else []
    let limitNote :=
      if !withinLimits then
        ["5200 плата за сбросы (ст. 638, 640): discharges exceeding permit norms/limits are outside art. 640(2)–(6) coefficients; administrative sanctions under the Environmental Code are not modelled"]
      else []
    let unknownCount := (items.filter fun j => (itemRow? j).isNone).length
    let unknownNote :=
      if unknownCount > 0 then
        [s!"5200 плата за сбросы (ст. 639 п. 7–9): {unknownCount} item(s) did not match wastewater discharge rows 1–13"]
      else []
    mrpNote ++ limitNote ++ unknownNote

/-! ## Checks (hand figures from Tax Code 2025 No. 214-VIII art. 639(7)–(9), 640(2)–(6)) -/

-- Row 9 (sulfates / Сульфаты (анион) / Сульфаттар (анион)): enacted rates
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lookupRowByNum 9).map (·.rate2026) == some 80
#guard (lookupRowByNum 9).map (·.rate2028) == some 16
#guard (lookupRowByNum 9).map (·.rate2031) == some 24
#guard (lookupRowByKey "sulfates").map (·.row) == some 9
#guard (lookupRowByKey "SO4").map (·.row) == some 9

-- Difference between 2x/3x 2026 rate (1.60 / 2.40 MRP/t) and enacted row 9 rate (0.16 / 0.24 MRP/t) = 1.44 / 2.16 MRP/t
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (2 * 80 - 16) == 144
#guard (3 * 80 - 24) == 216

-- Hand figure: 1 tonne sulfates, 2026–2027, Cat I non-life-support, coeff 1.0, MRP 4325
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeKzt 80 100 4325 1000 == 3460
-- Hand figure: 1 tonne sulfates, 2028–2030, Cat I non-life-support, coeff 1.0, MRP 4325 (0.16 * 4325 = 692)
#guard computeFeeKzt 16 100 4325 1000 == 692
-- Hand figure: 1 tonne sulfates, 2028–2030, Cat I Top-50 non-life-support (art. 640(4)(1) coeff 4.0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeKzt 16 400 4325 1000 == 2768
-- Hand figure: 1 tonne sulfates, 2031–2033, Cat I non-Top-50 non-life-support (art. 639(8)(2) 0.24, art. 640(5)(2) coeff 2.0)
#guard computeFeeKzt 24 200 4325 1000 == 2076
-- Hand figure: 1 tonne sulfates, 2031–2033, Cat I Top-50 non-life-support (art. 639(8)(2) 0.24, art. 640(5)(1) coeff 8.0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeKzt 24 800 4325 1000 == 8304
-- Hand figure: 1 tonne sulfates, 2034–2036, Cat I non-Top-50 non-life-support (art. 639(8)(2) 0.24, art. 640(6)(2) coeff 4.0)
#guard computeFeeKzt 24 400 4325 1000 == 4152
-- Hand figure: 1 tonne sulfates, 2034–2036, Cat I non-Top-50 life-support utility (art. 639(9) 0.8, art. 640(6)(2) coeff 0.72)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeKzt 80 72 4325 1000 == 2491
-- Hand figure: 1 tonne sulfates, 2037+, Cat I non-life-support (art. 639(8)(2) 0.24, coeff 1.0)
#guard computeFeeKzt 24 100 4325 1000 == 1038
-- Hand figure: row 12 chlorides, 1 tonne, 2028–2030, Cat I non-life-support, coeff 1.0 (0.4 * 4325 = 1730)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeKzt 40 100 4325 1000 == 1730
-- Hand figure: KER within limits (art. 640(2)) -> coeff 0
#guard (wastewaterCoef 1 false false true true true .y2028_2030).1 == 0
-- Hand figure: Cat I non-life-support Top-50 in 2028–2030 -> coeff 400 (4.0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (wastewaterCoef 1 false false true false true .y2028_2030).1 == 400
-- Hand figure: Cat I life-support non-Top-50 utility in 2034–2036 -> coeff 72 (0.72)
#guard (wastewaterCoef 1 true true false false true .y2034_2036).1 == 72

end KzGlobal.Y2026.Req93Env639Water
