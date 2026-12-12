import KzGlobal.Y2026.Subsoil
import TaxKernel.Keys

/-!
# Kazakhstan 2026: Environmental fee base tables for Category II and III facilities
# (Tax Code of 18 July 2025 No. 214-VIII, art. 639(2), (7), (10); RU vs KZ official text)

Worker: 4 Neon (job `mfx100`).
Tax year in force: **2026** (Tax Code of 18 July 2025 No. 214-VIII enters into force on
1 January 2026).

## Primary Official Sources (URL, date/version, SHA-256)
1. **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII**, arts. 637, 638,
   639(1)–(2), (4), (7), (9), (10), (12), 640(1)–(3) (in force 2026-01-01):
   - Russian official text: `https://adilet.zan.kz/rus/docs/K2500000214`, held copy
     `global/y2026/workB/fetch/kz/tc2025.html.txt`,
     SHA-256 `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`.
   - Kazakh official text: `https://old.adilet.zan.kz/kaz/docs/K2500000214`, fetched
     HTTP 200 (5,239,033 bytes),
     SHA-256 `8dc3417d66eac65fff0058d10952b49e4957abd77a6fce90fff7e693bac38945`.
2. **Law of the Republic of Kazakhstan of 8 December 2025 No. 239-VIII "On the Republican
   Budget for 2026–2028"**, art. 7(4) (in force 2026-01-01):
   - Russian official text: `https://adilet.zan.kz/rus/docs/Z2500000239`, held copy
     `global/y2026/workB/fetch/kz/budget2026.html.txt`,
     SHA-256 `b908348730d8dbab186b6b93197038ce9bb0664a4b012ef1b9399d7f5805e6bd`.
   - Verbatim operative text: `«4) месячный расчетный показатель – 4 325 тенге;»` (2026 МРП = `4 325` KZT).

## Verbatim Statutory Provisions and RU vs KZ Text Divergence
- **Art. 637(1)** (payers):
  `«Плательщиками платы являются операторы объектов I, II и III категорий, определенные в соответствии с Экологическим кодексом Республики Казахстан.»`
  (Category IV operators are not payers.)
- **Art. 637(3)** (KFH special tax regime exemption):
  `«Не являются плательщиками платы плательщики, применяющие специальный налоговый режим для крестьянских или фермерских хозяйств, по объектам обложения, связанным с осуществлением деятельности, на которую распространяется такой специальный налоговый режим.»`
- **Art. 639(1)** (MRP basis):
  `«1. Ставки платы определяются в размере, кратном месячному расчетному показателю, действующему на первое число налогового периода.»`
- **Art. 639(2)** (stationary-source air emissions, 16 rows — RU includes Cat II & III, KZ excludes them):
  - RU: `«2. Ставки платы за выбросы загрязняющих веществ от стационарных источников объектов первой категории, за исключением объектов жизнеобеспечения первой категории с 1 января 2026 года до 1 января 2028 года и объектов второй, третьей категорий, составляют:»`
  - KZ: `«2. 2026 жылғы 1 қаңтардан бастап 2028 жылғы 1 қаңтарға дейін тыныс-тіршілікті қамтамасыз ететін бірінші санаттағы объектілерді және екінші, үшінші санаттағы объектілерді қоспағанда, бірінші санаттағы объектілердің стационарлық көздерінен ластаушы заттардың шығарындылары үшін төлемақы мөлшерлемелері мыналарды құрайды:»`
- **Art. 639(7)** (wastewater discharges, 13 rows — RU includes Cat II & III, KZ excludes them):
  - RU: `«7. Ставки платы за сбросы загрязняющих веществ объектов первой категории, за исключением объектов жизнеобеспечения первой категории с 1 января 2026 года до 1 января 2028 года и объектов второй, третьей категорий, составляют:»`
  - KZ: `«7. 2026 жылғы 1 қаңтардан бастап 2028 жылғы 1 қаңтарға дейін тыныс-тіршілікті қамтамасыз ететін бірінші санаттағы объектілерді және екінші, үшінші санаттардағы объектілерді қоспағанда, бірінші санаттағы объектілердің ластаушы заттардың төгінділері үшін төлемақы мөлшерлемелері мыналарды құрайды:»`
- **Art. 639(10)** (waste burial, 14 leaf rows — RU includes Cat II & III, KZ excludes them):
  - RU: `«10. Ставки платы за захоронение отходов производства и потребления объектов первой категории, за исключением объектов жизнеобеспечения первой категории с 1 января 2026 года до 1 января 2028 года и объектов второй, третьей категорий, составляют:»`
  - KZ: `«10. 2026 жылғы 1 қаңтардан бастап 2028 жылғы 1 қаңтарға дейін тыныс-тіршілікті қамтамасыз ететін бірінші санаттағы объектілерді және екінші, үшінші санаттардағы объектілерді қоспағанда, бірінші санаттағы объектілердің өндіру мен тұтыну қалдықтарын көмгені үшін төлемақы мөлшерлемелері мыналарды құрайды:»`
- Because art. 639(3)–(4), (8)–(9), and (11)–(12) apply solely to Category I objects (`бірінші санаттағы объектілер`),
  the Kazakh official text establishes **no statutory base rate table** for Category II and III facilities
  in art. 639(2), (7), and (10) (statutory rate = 0 MRP). Both official texts contain identical numeric
  tables for the rates themselves.
- **Art. 640(2)–(3)** (2026–2027 coefficients within permit norms/limits or declared volumes):
  - Art. 640(2): coefficient `0` for objects with a Complex Environmental Permit (КЭР) within norms/limits.
  - Art. 640(3)(1): Top-50 Category I: `0,6` (air pt. 4), `0,86` (water pt. 9), `0,1` (waste pt. 12 row 1.2.4)
    for life-support utilities/power producers; `2` (pts. 2, 5, 7, 10, 13) for other Top-50 Category I.
  - Art. 640(3)(2): Non-Top-50 Category I (and Category II/III heading):
    - `0,3` (pt. 4), `0,43` (pt. 9), `0,05` (pt. 12 row 1.2.4) for life-support utilities/power producers;
    - `0,2` (pt. 12 row 1.2.1) for municipal landfill operators burying household MSW from individuals;
    - Note that in 2026–2027 the reduced coefficients in art. 640(3)(2) expressly cite only points 4, 9, and 12
      (Category I life-support tables), not points 2, 7, or 10; hence Category II/III operators on pts. 2, 7, 10
      have coefficient `1,0` (unless КЭР `0`).

## Statutory Conditions Checklist
1. Operator of Category I, II, or III facility (art. 637(1)): **input** `envCategory` (`1`|`2`|`3`|`4` or
   `"I"`|`"II"`|`"III"`|`"IV"`, default `2` for this module; Category IV or other yields 0 KZT).
2. KFH special tax regime exemption (art. 637(3)): **input flag** `envKfhExempt` / `kfhSpecialRegime` (0 KZT).
3. Official text version (RU vs KZ divergence in art. 639(2), (7), (10)): **input** `envTextVersion` / `envLang`
   (`"ru"` default -> RU text base tables apply to Cat II/III; `"kz"` or `"kk"` -> KZ text omits Cat II/III
   via `қоспағанда`, so statutory base rate is 0 MRP for Cat II/III while Cat I remains taxable).
4. Actual negative impact volume within permit norms/limits (Cat I/II) or declared volume (Cat III)
   (art. 638, 640(1)–(3)): **modelled** via item quantities and `envWithinPermitLimits` (default `true`);
   above-limit administrative sanctions under the Environmental Code are **not modelled** (unsupported note emitted).
5. Complex Environmental Permit (КЭР) coefficient `0` (art. 640(2)): **input flag** `envComplexPermit` (default `false`).
6. Category I Top-50 / life-support / utility / landfill MSW coefficients (art. 640(3)): **input flags**
   `envTop50`, `envLifeSupport`, `envUtility`, `envMunicipalLandfill` / `envLandfillHouseholdMsw`.
7. Mobile-source emissions (art. 639(6)), gas flaring (art. 639(5)), and open-pit sulfur storage (art. 639(13)):
   **not modelled** in this module (outside art. 639(2), (7), (10)).
8. Sub-national level: National republican tax (Tax Code No. 214-VIII); no maslikhat rate multiplier in art. 639.

## New Input Keys (company object or root JSON; zero overlap with existing families)
- `envCat23Air`: JSON array of air emission items under art. 639(2) (rows 1–16):
  `{"row": 1, "tonnes": 10}` or `{"pollutant": "SOx", "kg": 500}` (row 16 benzapyrene also accepts `"grams"`).
- `envCat23Water`: JSON array of wastewater discharge items under art. 639(7) (rows 1–13):
  `{"row": 9, "tonnes": 10}` or `{"pollutant": "sulfates", "kg": 1000}`.
- `envCat23Waste` / `envWasteBurial`: JSON array of waste burial items under art. 639(10) (rows `1.1.1`–`1.2.6.4`):
  `{"row": "1.1.1", "tonnes": 5}` or `{"waste": "overburden", "tonnes": 100}` or
  `{"row": "1.2.6.1", "gbq": 10}` (`"milliGbq"` also supported for radioactive rows `1.2.6.1`–`1.2.6.4`).
- `envCat23Items`: optional unified array where each element includes `"media"` (`"air"` | `"water"` | `"waste"`).
- Optional modifiers: `envCategory` (default `2`), `envTextVersion` / `envLang` (`"ru"` default | `"kz"` | `"kk"`),
  `envKfhExempt` / `kfhSpecialRegime`, `envComplexPermit`, `envWithinPermitLimits` (default `true`),
  `envTop50`, `envLifeSupport`, `envUtility`, `envMunicipalLandfill` / `envLandfillHouseholdMsw`,
  `envMrp` (default `4325`).
-/

namespace KzGlobal.Y2026.Req100Env639Cat23
open TaxKernel TaxKernel.Global

/-- 2026 МРП = 4 325 KZT (Law No. 239-VIII of 8 Dec 2025 art. 7(4)). -/
def mrp26 : Int := Subsoil.mrp26

inductive TextVersion where
  | ru
  | kz
  deriving BEq, Repr

/-- Art. 639(2) stationary-source air emission row (rate in hundredths of МРП per unit). -/
structure AirRow where
  row : Nat
  key : String
  nameRu : String
  perKg : Bool
  rateH : Int
  deriving Repr

/-- Art. 639(2) statutory base table (16 rows, verbatim in RU and KZ texts). -/
def airRows : List AirRow :=
  [ { row := 1,  key := "sox",          nameRu := "Оксиды серы (SOx)",      perKg := false, rateH := 2000 }    -- 20 МРП/т
  , { row := 2,  key := "nox",          nameRu := "Оксиды азота (NOx)",     perKg := false, rateH := 2000 }    -- 20 МРП/т
  , { row := 3,  key := "dustAsh",      nameRu := "Пыль и зола",            perKg := false, rateH := 1000 }    -- 10 МРП/т
  , { row := 4,  key := "lead",         nameRu := "Свинец и его соединения",perKg := false, rateH := 398600 }  -- 3 986 МРП/т
  , { row := 5,  key := "h2s",          nameRu := "Сероводород",            perKg := false, rateH := 12400 }   -- 124 МРП/т
  , { row := 6,  key := "phenols",      nameRu := "Фенолы",                 perKg := false, rateH := 33200 }   -- 332 МРП/т
  , { row := 7,  key := "hydrocarbons", nameRu := "Углеводороды",           perKg := false, rateH := 32 }      -- 0,32 МРП/т
  , { row := 8,  key := "formaldehyde", nameRu := "Формальдегид",           perKg := false, rateH := 33200 }   -- 332 МРП/т
  , { row := 9,  key := "co",           nameRu := "Монооксид углерода",     perKg := false, rateH := 32 }      -- 0,32 МРП/т
  , { row := 10, key := "methane",      nameRu := "Метан",                  perKg := false, rateH := 2 }       -- 0,02 МРП/т
  , { row := 11, key := "soot",         nameRu := "Сажа",                   perKg := false, rateH := 2400 }    -- 24 МРП/т
  , { row := 12, key := "ironOxides",   nameRu := "Окислы железа",          perKg := false, rateH := 3000 }    -- 30 МРП/т
  , { row := 13, key := "ammonia",      nameRu := "Аммиак",                 perKg := false, rateH := 2400 }    -- 24 МРП/т
  , { row := 14, key := "chromium6",    nameRu := "Хром шестивалентный",    perKg := false, rateH := 79800 }   -- 798 МРП/т
  , { row := 15, key := "copperOxides", nameRu := "Окислы меди",            perKg := false, rateH := 59800 }   -- 598 МРП/т
  , { row := 16, key := "benzapyrene",  nameRu := "Бенз(а)пирен",           perKg := true,  rateH := 99660 }   -- 996,6 МРП/кг
  ]

/-- Art. 639(7) wastewater discharge row (rate in hundredths of МРП per tonne). -/
structure WaterRow where
  row : Nat
  key : String
  nameRu : String
  rateH : Int
  deriving Repr

/-- Art. 639(7) statutory base table (13 rows, verbatim in RU and KZ texts). -/
def waterRows : List WaterRow :=
  [ { row := 1,  key := "nitrites",        nameRu := "Нитриты",                                      rateH := 134000 }  -- 1 340 МРП/т
  , { row := 2,  key := "zinc",            nameRu := "Цинк",                                         rateH := 268000 }  -- 2 680 МРП/т
  , { row := 3,  key := "copper",          nameRu := "Медь",                                         rateH := 2680400 } -- 26 804 МРП/т
  , { row := 4,  key := "bod",             nameRu := "Биологическое потребление кислорода",          rateH := 800 }     -- 8 МРП/т
  , { row := 5,  key := "ammoniumSalt",    nameRu := "Аммоний солевой",                              rateH := 6800 }    -- 68 МРП/т
  , { row := 6,  key := "oilProducts",     nameRu := "Нефтепродукты",                                rateH := 53600 }   -- 536 МРП/т
  , { row := 7,  key := "nitrates",        nameRu := "Нитраты",                                      rateH := 200 }     -- 2 МРП/т
  , { row := 8,  key := "totalIron",       nameRu := "Железо общее",                                 rateH := 26800 }   -- 268 МРП/т
  , { row := 9,  key := "sulfates",        nameRu := "Сульфаты (анион)",                             rateH := 80 }      -- 0,8 МРП/т
  , { row := 10, key := "suspendedSolids", nameRu := "Взвешенные вещества",                          rateH := 200 }     -- 2 МРП/т
  , { row := 11, key := "surfactants",     nameRu := "Синтетические поверхностно-активные вещества", rateH := 5400 }    -- 54 МРП/т
  , { row := 12, key := "chlorides",       nameRu := "Хлориды (анион)",                              rateH := 20 }      -- 0,2 МРП/т
  , { row := 13, key := "aluminum",        nameRu := "Алюминий",                                     rateH := 5400 }    -- 54 МРП/т
  ]

/-- Art. 639(10) waste burial row (rate in thousandths of МРП per tonne or per GBq). -/
structure WasteRow where
  code : String
  key : String
  nameRu : String
  perGbq : Bool
  rateM : Int
  deriving Repr

/-- Art. 639(10) statutory base table (14 leaf rows, verbatim in RU and KZ texts). -/
def wasteRows : List WasteRow :=
  [ { code := "1.1.1",   key := "hazardous",              nameRu := "опасные отходы",                       perGbq := false, rateM := 8010 } -- 8,01 МРП/т
  , { code := "1.1.2",   key := "nonHazardous",           nameRu := "неопасные отходы",                     perGbq := false, rateM := 1060 } -- 1,06 МРП/т
  , { code := "1.2.1",   key := "municipal",              nameRu := "Коммунальные отходы (ТБО, ил КОС)",    perGbq := false, rateM := 380 }  -- 0,38 МРП/т
  , { code := "1.2.2.1", key := "overburden",             nameRu := "вскрышные породы",                     perGbq := false, rateM := 4 }    -- 0,004 МРП/т
  , { code := "1.2.2.2", key := "hostRock",               nameRu := "вмещающие породы",                     perGbq := false, rateM := 26 }   -- 0,026 МРП/т
  , { code := "1.2.2.3", key := "tailings",               nameRu := "отходы обогащения",                    perGbq := false, rateM := 20 }   -- 0,02 МРП/т
  , { code := "1.2.2.4", key := "miningSlags",            nameRu := "шлаки, шламы (горнодобывающие)",       perGbq := false, rateM := 38 }   -- 0,038 МРП/т
  , { code := "1.2.3",   key := "metallurgicalSlags",     nameRu := "шлаки, шламы металлургического передела", perGbq := false, rateM := 38 }-- 0,038 МРП/т
  , { code := "1.2.4",   key := "ashSlag",                nameRu := "Зола и золошлаки",                     perGbq := false, rateM := 660 }  -- 0,66 МРП/т
  , { code := "1.2.5",   key := "agricultural",           nameRu := "Отходы сельхозпроизводства",           perGbq := false, rateM := 2 }    -- 0,002 МРП/т
  , { code := "1.2.6.1", key := "radioactiveTransuranic", nameRu := "радиоактивные трансурановые",          perGbq := true,  rateM := 760 }  -- 0,76 МРП/Гбк
  , { code := "1.2.6.2", key := "radioactiveAlpha",       nameRu := "альфа-радиоактивные",                  perGbq := true,  rateM := 380 }  -- 0,38 МРП/Гбк
  , { code := "1.2.6.3", key := "radioactiveBeta",        nameRu := "бета-радиоактивные",                   perGbq := true,  rateM := 40 }   -- 0,04 МРП/Гбк
  , { code := "1.2.6.4", key := "radioactiveAmpoule",     nameRu := "ампульные радиоактивные источники",    perGbq := true,  rateM := 380 }  -- 0,38 МРП/Гбк
  ]

def lookupAirByNum (n : Nat) : Option AirRow :=
  airRows.find? (·.row == n)

def canonicalAirKey (s : String) : String :=
  match s with
  | "sox" | "SOx" | "SO2" | "sulfurOxides" => "sox"
  | "nox" | "NOx" | "NO2" | "nitrogenOxides" => "nox"
  | "dustAsh" | "dust" | "ash" | "particulates" => "dustAsh"
  | "lead" | "Pb" => "lead"
  | "h2s" | "H2S" | "hydrogenSulfide" => "h2s"
  | "phenols" | "phenol" => "phenols"
  | "hydrocarbons" | "HC" => "hydrocarbons"
  | "formaldehyde" | "CH2O" => "formaldehyde"
  | "co" | "CO" | "carbonMonoxide" => "co"
  | "methane" | "CH4" => "methane"
  | "soot" | "carbonBlack" => "soot"
  | "ironOxides" | "FeO" | "Fe2O3" => "ironOxides"
  | "ammonia" | "NH3" => "ammonia"
  | "chromium6" | "Cr6" | "hexavalentChromium" => "chromium6"
  | "copperOxides" | "CuO" => "copperOxides"
  | "benzapyrene" | "benzoapyrene" | "BaP" => "benzapyrene"
  | other => other

def lookupAirByKey (k : String) : Option AirRow :=
  let ck := canonicalAirKey k
  airRows.find? (·.key == ck)

def lookupWaterByNum (n : Nat) : Option WaterRow :=
  waterRows.find? (·.row == n)

def canonicalWaterKey (s : String) : String :=
  match s with
  | "nitrites" | "NO2" => "nitrites"
  | "zinc" | "Zn" => "zinc"
  | "copper" | "Cu" => "copper"
  | "bod" | "BOD" | "biologicalOxygenDemand" => "bod"
  | "ammoniumSalt" | "ammonium" | "NH4" => "ammoniumSalt"
  | "oilProducts" | "petroleumProducts" | "oil" => "oilProducts"
  | "nitrates" | "NO3" => "nitrates"
  | "totalIron" | "iron" | "Fe" => "totalIron"
  | "sulfates" | "sulphates" | "sulfate" | "SO4" => "sulfates"
  | "suspendedSolids" | "TSS" => "suspendedSolids"
  | "surfactants" | "syntheticSurfactants" | "SPAV" => "surfactants"
  | "chlorides" | "chloride" | "Cl" => "chlorides"
  | "aluminum" | "aluminium" | "Al" => "aluminum"
  | other => other

def lookupWaterByKey (k : String) : Option WaterRow :=
  let ck := canonicalWaterKey k
  waterRows.find? (·.key == ck)

def canonicalWasteKey (s : String) : String :=
  match s with
  | "hazardous" | "hazardousWaste" | "1.1.1" => "hazardous"
  | "nonHazardous" | "nonHazardousWaste" | "1.1.2" => "nonHazardous"
  | "municipal" | "msw" | "MSW" | "tbo" | "sludge" | "1.2.1" => "municipal"
  | "overburden" | "1.2.2.1" => "overburden"
  | "hostRock" | "1.2.2.2" => "hostRock"
  | "tailings" | "enrichmentWaste" | "1.2.2.3" => "tailings"
  | "miningSlags" | "miningSludges" | "1.2.2.4" => "miningSlags"
  | "metallurgicalSlags" | "metallurgicalSludges" | "1.2.3" => "metallurgicalSlags"
  | "ashSlag" | "ashAndSlag" | "ash" | "1.2.4" => "ashSlag"
  | "agricultural" | "manure" | "agriWaste" | "1.2.5" => "agricultural"
  | "radioactiveTransuranic" | "transuranic" | "1.2.6.1" => "radioactiveTransuranic"
  | "radioactiveAlpha" | "alpha" | "1.2.6.2" => "radioactiveAlpha"
  | "radioactiveBeta" | "beta" | "1.2.6.3" => "radioactiveBeta"
  | "radioactiveAmpoule" | "ampoule" | "1.2.6.4" => "radioactiveAmpoule"
  | other => other

private def stripAscii (s : String) : String :=
  let cs := s.toList.dropWhile (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
  let cs' := cs.reverse.dropWhile (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
  String.ofList cs'.reverse

private def stripTrailingDot (s : String) : String :=
  let cs := s.toList.reverse
  match cs with
  | '.' :: rest => String.ofList rest.reverse
  | _ => s

def lookupWasteByCodeOrKey (s : String) : Option WasteRow :=
  let codeNorm := stripTrailingDot (stripAscii s)
  match wasteRows.find? (·.code == codeNorm) with
  | some r => some r
  | none =>
    let ck := canonicalWasteKey codeNorm
    wasteRows.find? (·.key == ck)

/-- Whether Category II/III base tables apply under the chosen official text version.
    In the RU text, art. 639(2), (7), (10) cover Cat II & III; in the KZ text, `қоспағанда`
    excludes Cat II & III and no other paragraph provides a rate table for them (rate = 0). -/
def isCat23Omitted (cat : Int) (ver : TextVersion) : Bool :=
  (cat == 2 || cat == 3) && ver == .kz

/-- Art. 640(2)–(3) 2026 coefficient (in hundredths) for air emissions (pts. 2 / 4). -/
def airCoef26 (cat : Int) (lifeSupport utility top50 ker withinLimits : Bool) : Int × String :=
  if !withinLimits then
    (100, "ст. 640 (вне нормативов/лимитов)")
  else if ker then
    (0, "ст. 640 п. 2")
  else if cat == 1 && top50 && lifeSupport && utility then
    (60, "ст. 640 п. 3 подп. 1)")
  else if cat == 1 && top50 && !lifeSupport then
    (200, "ст. 640 п. 3 подп. 1)")
  else if cat == 1 && !top50 && lifeSupport && utility then
    (30, "ст. 640 п. 3 подп. 2)")
  else
    (100, "ст. 640 п. 3")

/-- Art. 640(2)–(3) 2026 coefficient (in hundredths) for wastewater discharges (pts. 7 / 9). -/
def waterCoef26 (cat : Int) (lifeSupport utility top50 ker withinLimits : Bool) : Int × String :=
  if !withinLimits then
    (100, "ст. 640 (вне нормативов/лимитов)")
  else if ker then
    (0, "ст. 640 п. 2")
  else if cat == 1 && top50 && lifeSupport && utility then
    (86, "ст. 640 п. 3 подп. 1)")
  else if cat == 1 && top50 && !lifeSupport then
    (200, "ст. 640 п. 3 подп. 1)")
  else if cat == 1 && !top50 && lifeSupport && utility then
    (43, "ст. 640 п. 3 подп. 2)")
  else
    (100, "ст. 640 п. 3")

/-- Art. 640(2)–(3) 2026 coefficient (in hundredths) for waste burial (pts. 10 / 12).
    In 2026–2027, art. 640(3)(1)–(2) reduced coefficients (0,1; 0,05 on row 1.2.4; 0,2 on row 1.2.1)
    expressly reference point 12 (Category I life-support table), not point 10. -/
def wasteCoef26 (rowCode : String) (cat : Int) (lifeSupport utility top50 ker withinLimits landfillMsw : Bool) : Int × String :=
  if !withinLimits then
    (100, "ст. 640 (вне лимитов)")
  else if ker then
    (0, "ст. 640 п. 2")
  else if cat == 1 && top50 && lifeSupport && utility && rowCode == "1.2.4" then
    (10, "ст. 640 п. 3 подп. 1)")
  else if cat == 1 && top50 && !lifeSupport then
    (200, "ст. 640 п. 3 подп. 1)")
  else if cat == 1 && !top50 && lifeSupport && utility && rowCode == "1.2.4" then
    (5, "ст. 640 п. 3 подп. 2)")
  else if cat == 1 && !top50 && lifeSupport && landfillMsw && rowCode == "1.2.1" then
    (20, "ст. 640 п. 3 подп. 2)")
  else
    (100, "ст. 640 п. 3")

/-- Fee in KZT for rates given in hundredths of МРП per unit (air & water).
    `qMilliUnit` is thousandths of the rate unit: kg for per-tonne rows; grams for per-kg row 16. -/
def computeFeeHundredths (rateH coefH mrp qMilliUnit : Int) : Int :=
  if qMilliUnit <= 0 || rateH <= 0 || coefH <= 0 || mrp <= 0 then 0
  else
    divR .halfUp (coefH * rateH * mrp * qMilliUnit) (100 * 100 * 1000)

/-- Fee in KZT for rates given in thousandths of МРП per unit (waste burial, art. 639(10)).
    `qMilliUnit` is kg for per-tonne rows (`1.1.1`–`1.2.5`) or milli-GBq for per-GBq rows (`1.2.6.1`–`1.2.6.4`). -/
def computeFeeThousandths (rateM coefH mrp qMilliUnit : Int) : Int :=
  if qMilliUnit <= 0 || rateM <= 0 || coefH <= 0 || mrp <= 0 then 0
  else
    divR .halfUp (coefH * rateM * mrp * qMilliUnit) (100 * 1000 * 1000)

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
      | _ => 2
  | none => 2

private def readTextVersion (g : CanonGlobal) : TextVersion :=
  let s :=
    let v := readStr g "envTextVersion"
    if v != "" then v else readStr g "envLang"
  match s.toLower with
  | "kz" | "kk" | "kaz" | "kazakh" => .kz
  | _ => .ru

private def itemStr (j : Lean.Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok v => (v.getStr?).toOption.getD ""
  | .error _ => ""

private def readAllItems (g : CanonGlobal) : List Lean.Json × List Lean.Json × List Lean.Json :=
  if g.entity != .company then ([], [], [])
  else
    let airDirect := readArr g "envCat23Air"
    let waterDirect := readArr g "envCat23Water"
    let wasteDirect :=
      let a := readArr g "envCat23Waste"
      if !a.isEmpty then a else readArr g "envWasteBurial"
    let unified := readArr g "envCat23Items"
    let uAir := unified.filter fun j =>
      let m := (let s := itemStr j "media"; if s != "" then s else itemStr j "kind").toLower
      m == "air" || m == "emissions" || m == "stationary"
    let uWater := unified.filter fun j =>
      let m := (let s := itemStr j "media"; if s != "" then s else itemStr j "kind").toLower
      m == "water" || m == "wastewater" || m == "discharges"
    let uWaste := unified.filter fun j =>
      let m := (let s := itemStr j "media"; if s != "" then s else itemStr j "kind").toLower
      m == "waste" || m == "burial" || m == "wasteburial" || m == "waste_burial"
    (airDirect ++ uAir, waterDirect ++ uWater, wasteDirect ++ uWaste)

private def itemAirRow? (j : Lean.Json) : Option AirRow :=
  match j.getObjVal? TaxKernel.K.«row».name with
  | .ok v =>
    match jsonToInt? v with
    | some n => if n > 0 then lookupAirByNum n.toNat else none
    | none =>
      match v.getStr? with
      | .ok s =>
        match (stripAscii s).toNat? with
        | some n => lookupAirByNum n
        | none => lookupAirByKey s
      | .error _ => none
  | .error _ =>
    match j.getObjVal? TaxKernel.K.«pollutant».name with
    | .ok v => (v.getStr?).toOption.bind lookupAirByKey
    | .error _ => none

private def itemWaterRow? (j : Lean.Json) : Option WaterRow :=
  match j.getObjVal? TaxKernel.K.«row».name with
  | .ok v =>
    match jsonToInt? v with
    | some n => if n > 0 then lookupWaterByNum n.toNat else none
    | none =>
      match v.getStr? with
      | .ok s =>
        match (stripAscii s).toNat? with
        | some n => lookupWaterByNum n
        | none => lookupWaterByKey s
      | .error _ => none
  | .error _ =>
    match j.getObjVal? TaxKernel.K.«pollutant».name with
    | .ok v => (v.getStr?).toOption.bind lookupWaterByKey
    | .error _ => none

private def itemWasteRow? (j : Lean.Json) : Option WasteRow :=
  let fromKey (k : String) : Option WasteRow :=
    match j.getObjVal? k with
    | .ok v => (v.getStr?).toOption.bind lookupWasteByCodeOrKey
    | .error _ => none
  match fromKey "row" with
  | some r => some r
  | none =>
    match fromKey "code" with
    | some r => some r
    | none =>
      match fromKey "waste" with
    | some r => some r
    | none =>
      match fromKey "pollutant" with
      | some r => some r
      | none => fromKey "kind"

/-- Quantity in thousandths of the rate unit for air rows:
    per-tonne rows -> kg; per-kg row (benzapyrene) -> grams. -/
private def itemAirMilliUnits (j : Lean.Json) (perKg : Bool) : Int :=
  if perKg then
    match j.getObjVal? TaxKernel.K.«grams».name with
    | .ok v => pos ((jsonToInt? v).getD 0)
    | .error _ =>
      match j.getObjVal? TaxKernel.K.«kg».name with
      | .ok v => pos ((jsonToScaledInt? v 1000).getD 0)
      | .error _ =>
        match j.getObjVal? TaxKernel.K.«tonnes».name with
        | .ok v => pos ((jsonToScaledInt? v 1000000).getD 0)
        | .error _ => 0
  else
    match j.getObjVal? TaxKernel.K.«kg».name with
    | .ok v => pos ((jsonToInt? v).getD 0)
    | .error _ =>
      match j.getObjVal? TaxKernel.K.«tonnes».name with
      | .ok v => pos ((jsonToScaledInt? v 1000).getD 0)
      | .error _ => 0

private def itemWaterKg (j : Lean.Json) : Int :=
  match j.getObjVal? TaxKernel.K.«kg».name with
  | .ok v => pos ((jsonToInt? v).getD 0)
  | .error _ =>
    match j.getObjVal? TaxKernel.K.«tonnes».name with
    | .ok v => pos ((jsonToScaledInt? v 1000).getD 0)
    | .error _ => 0

private def itemWasteMilliUnits (j : Lean.Json) (perGbq : Bool) : Int :=
  if perGbq then
    match j.getObjVal? TaxKernel.K.«milliGbq».name with
    | .ok v => pos ((jsonToInt? v).getD 0)
    | .error _ =>
      match j.getObjVal? TaxKernel.K.«gbq».name with
      | .ok v => pos ((jsonToScaledInt? v 1000).getD 0)
      | .error _ => 0  -- `GBq` is rewritten to the canonical `gbq` (kernel 2.25.0 keyAliases) before the model sees the line
  else
    match j.getObjVal? TaxKernel.K.«kg».name with
    | .ok v => pos ((jsonToInt? v).getD 0)
    | .error _ =>
      match j.getObjVal? TaxKernel.K.«tonnes».name with
      | .ok v => pos ((jsonToScaledInt? v 1000).getD 0)
      | .error _ => 0

def envCat23Charges (g : CanonGlobal) : List Charge :=
  let (airItems, waterItems, wasteItems) := readAllItems g
  if airItems.isEmpty && waterItems.isEmpty && wasteItems.isEmpty then []
  else
    let cat := readCategory g
    let kfhExempt := readBool g "envKfhExempt" false || readBool g "kfhSpecialRegime" false
    -- Art. 637(1): only Category I, II, III operators are payers; art. 637(3): KFH special regime exempt.
    if kfhExempt || (cat != 1 && cat != 2 && cat != 3) then []
    else
      let ver := readTextVersion g
      let omitted := isCat23Omitted cat ver
      let lifeSupport := readBool g "envLifeSupport" false
      let utility := readBool g "envUtility" false
      let top50 := readBool g "envTop50" false
      let ker := readBool g "envComplexPermit" false
      let withinLimits := readBool g "envWithinPermitLimits" true
      let landfillMsw := readBool g "envMunicipalLandfill" false || readBool g "envLandfillHouseholdMsw" false
      let mrp :=
        match readInt? g "envMrp" with
        | some m => if m > 0 then m else mrp26
        | none => mrp26

      let (aCoef, aCoefCite) := airCoef26 cat lifeSupport utility top50 ker withinLimits
      let airCharges := airItems.filterMap fun j =>
        (itemAirRow? j).map fun r =>
          let qM := itemAirMilliUnits j r.perKg
          let effRateH := if omitted then 0 else r.rateH
          let fee := computeFeeHundredths effRateH aCoef mrp qM
          let pt := if cat == 1 && lifeSupport then "ст. 639 п. 4" else "ст. 639 п. 2"
          let stat :=
            if omitted then
              s!"Салық кодексі 2025 639-бап 2-тармақ (KZ мәтіні: екінші, үшінші санаттағы объектілерді қоспағанда — мөлшерлеме 0 МРП, стр. {r.row})"
            else
              let unitLbl := if r.perKg then "кг" else "тонну"
              s!"Налоговый кодекс 2025 ст. 637–638, {pt} стр. {r.row} ({r.rateH} сотых МРП за {unitLbl}, МРП {mrp}), {aCoefCite} (коэффициент {aCoef} сотых)"
          charge .useOfGoods Subsoil.envName qM id (fun _ => fee)
            (event := s!"cat{cat} air {r.key} (row {r.row})")
            (statute := stat)

      let (wCoef, wCoefCite) := waterCoef26 cat lifeSupport utility top50 ker withinLimits
      let waterCharges := waterItems.filterMap fun j =>
        (itemWaterRow? j).map fun r =>
          let qKg := itemWaterKg j
          let effRateH := if omitted then 0 else r.rateH
          let fee := computeFeeHundredths effRateH wCoef mrp qKg
          let pt := if cat == 1 && lifeSupport then "ст. 639 п. 9" else "ст. 639 п. 7"
          let stat :=
            if omitted then
              s!"Салық кодексі 2025 639-бап 7-тармақ (KZ мәтіні: екінші, үшінші санаттардағы объектілерді қоспағанда — мөлшерлеме 0 МРП, стр. {r.row})"
            else
              s!"Налоговый кодекс 2025 ст. 637–638, {pt} стр. {r.row} ({r.rateH} сотых МРП за тонну, МРП {mrp}), {wCoefCite} (коэффициент {wCoef} сотых)"
          charge .useOfGoods Subsoil.envName qKg id (fun _ => fee)
            (event := s!"cat{cat} water {r.key} (row {r.row})")
            (statute := stat)

      let wasteCharges := wasteItems.filterMap fun j =>
        (itemWasteRow? j).map fun r =>
          let qM := itemWasteMilliUnits j r.perGbq
          let effRateM := if omitted then 0 else r.rateM
          let (wsCoef, wsCoefCite) := wasteCoef26 r.code cat lifeSupport utility top50 ker withinLimits landfillMsw
          let fee := computeFeeThousandths effRateM wsCoef mrp qM
          let pt := if cat == 1 && lifeSupport then "ст. 639 п. 12" else "ст. 639 п. 10"
          let stat :=
            if omitted then
              s!"Салық кодексі 2025 639-бап 10-тармақ (KZ мәтіні: екінші, үшінші санаттардағы объектілерді қоспағанда — мөлшерлеме 0 МРП, стр. {r.code})"
            else
              let unitLbl := if r.perGbq then "Гбк" else "тонну"
              s!"Налоговый кодекс 2025 ст. 637–638, {pt} стр. {r.code} ({r.rateM} тысячных МРП за {unitLbl}, МРП {mrp}), {wsCoefCite} (коэффициент {wsCoef} сотых)"
          charge .useOfGoods Subsoil.envName qM id (fun _ => fee)
            (event := s!"cat{cat} waste {r.key} (row {r.code})")
            (statute := stat)

      airCharges ++ waterCharges ++ wasteCharges

def family : Family :=
  { name := "5200 плата за негативное воздействие на окружающую среду: объекты II и III категорий (2026: ст. 639 п. 2, 7, 10)",
    covers := [],
    run := fun _ g _ => envCat23Charges g }

def unsupported (g : CanonGlobal) : List String :=
  let (airItems, waterItems, wasteItems) := readAllItems g
  if airItems.isEmpty && waterItems.isEmpty && wasteItems.isEmpty then []
  else
    let cat := readCategory g
    let ver := readTextVersion g
    let withinLimits := readBool g "envWithinPermitLimits" true
    let landfillMsw := readBool g "envMunicipalLandfill" false || readBool g "envLandfillHouseholdMsw" false
    let kzNote :=
      if isCat23Omitted cat ver then
        ["5200 плата за НВОС (ст. 639 п. 2, 7, 10 — KZ vs RU text): in the Kazakh official text of Tax Code No. 214-VIII (639-бап 2-, 7-, 10-тармақтар), `қоспағанда` excludes Category II and III facilities and no other paragraph sets rates for them, so the statutory fee drops to 0 KZT; set envTextVersion=\"ru\" for the Russian official text rates"]
      else []
    let limitNote :=
      if !withinLimits then
        ["5200 плата за НВОС (ст. 638, 640): volumes exceeding permit norms/limits are outside art. 640(2)–(3) coefficients; administrative sanctions under the Environmental Code are not modelled"]
      else []
    let landfillNote :=
      if (cat == 2 || cat == 3) && landfillMsw && !wasteItems.isEmpty then
        ["5200 плата за НВОС (ст. 640 п. 3 подп. 2)): the 0,2 household-MSW landfill coefficient in 2026–2027 cites row 1.2.1 of art. 639(12) (Category I life-support), not art. 639(10), so coefficient 1,0 applies to Category II/III under art. 639(10)"]
      else []
    let unknownAir := (airItems.filter fun j => (itemAirRow? j).isNone).length
    let unknownWater := (waterItems.filter fun j => (itemWaterRow? j).isNone).length
    let unknownWaste := (wasteItems.filter fun j => (itemWasteRow? j).isNone).length
    let unknownNote :=
      if unknownAir + unknownWater + unknownWaste > 0 then
        [s!"5200 плата за НВОС (ст. 639 п. 2, 7, 10): unmatched items (air={unknownAir}, water={unknownWater}, waste={unknownWaste})"]
      else []
    kzNote ++ limitNote ++ landfillNote ++ unknownNote

/-! ## Checks (hand figures from Tax Code 2025 No. 214-VIII art. 639(2), (7), (10), 640(2)–(3); MRP 2026 = 4 325 KZT) -/

-- Table sizes: 16 air rows, 13 water rows, 14 waste leaf rows
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard airRows.length == 16
#guard waterRows.length == 13
#guard wasteRows.length == 14

-- RU vs KZ omission rule: only Category II & III under KZ text are omitted
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isCat23Omitted 2 .kz == true
#guard isCat23Omitted 3 .kz == true
#guard isCat23Omitted 1 .kz == false
#guard isCat23Omitted 2 .ru == false
#guard isCat23Omitted 3 .ru == false

-- Art. 639(2) air hand figures (2026 MRP = 4 325 KZT, coeff 1.0):
-- Row 1 SOx (20 MRP/t): 10 tonnes -> 20 * 10 * 4325 = 865 000 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeHundredths 2000 100 4325 10000 == 865000
-- Row 10 methane (0.02 MRP/t): 100 tonnes -> 0.02 * 100 * 4325 = 8 650 KZT
#guard computeFeeHundredths 2 100 4325 100000 == 8650
-- Row 16 benzapyrene (996.6 MRP/kg): 1 kg (1000 g) -> 996.6 * 4325 = 4 310 295 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeHundredths 99660 100 4325 1000 == 4310295

-- Art. 639(7) water hand figures (2026 MRP = 4 325 KZT, coeff 1.0):
-- Row 6 oilProducts (536 MRP/t): 1 tonne -> 536 * 4325 = 2 318 200 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeHundredths 53600 100 4325 1000 == 2318200
-- Row 9 sulfates (0.8 MRP/t): 10 tonnes -> 0.8 * 10 * 4325 = 34 600 KZT
#guard computeFeeHundredths 80 100 4325 10000 == 34600
-- Row 12 chlorides (0.2 MRP/t): 5 tonnes -> 0.2 * 5 * 4325 = 4 325 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeHundredths 20 100 4325 5000 == 4325

-- Art. 639(10) waste burial hand figures (2026 MRP = 4 325 KZT, coeff 1.0):
-- Row 1.1.1 hazardous (8.01 MRP/t): 10 tonnes -> 8.01 * 10 * 4325 = 346 432.5 -> 346 433 KZT (half-up)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeThousandths 8010 100 4325 10000 == 346433
-- Row 1.1.2 nonHazardous (1.06 MRP/t): 100 tonnes -> 1.06 * 100 * 4325 = 458 450 KZT
#guard computeFeeThousandths 1060 100 4325 100000 == 458450
-- Row 1.2.1 municipal (0.38 MRP/t): 100 tonnes -> 0.38 * 100 * 4325 = 164 350 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeThousandths 380 100 4325 100000 == 164350
-- Row 1.2.2.1 overburden (0.004 MRP/t): 100 tonnes -> 0.004 * 100 * 4325 = 1 730 KZT
#guard computeFeeThousandths 4 100 4325 100000 == 1730
-- Row 1.2.2.2 hostRock (0.026 MRP/t): 100 tonnes -> 0.026 * 100 * 4325 = 11 245 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeThousandths 26 100 4325 100000 == 11245
-- Row 1.2.5 agricultural (0.002 MRP/t): 1000 tonnes -> 0.002 * 1000 * 4325 = 8 650 KZT
#guard computeFeeThousandths 2 100 4325 1000000 == 8650
-- Row 1.2.6.1 radioactiveTransuranic (0.76 MRP/GBq): 10 GBq -> 0.76 * 10 * 4325 = 32 870 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeFeeThousandths 760 100 4325 10000 == 32870
-- Row 1.2.6.3 radioactiveBeta (0.04 MRP/GBq): 50 GBq -> 0.04 * 50 * 4325 = 8 650 KZT
#guard computeFeeThousandths 40 100 4325 50000 == 8650

-- Art. 640(2)–(3) coefficients:
-- KER within limits -> 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (airCoef26 2 false false false true true).1 == 0
#guard (waterCoef26 2 false false false true true).1 == 0
#guard (wasteCoef26 "1.1.1" 2 false false false true true false).1 == 0
-- Cat II/III non-KER -> 1.0 (100 hundredths)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (airCoef26 2 false true false false true).1 == 100
#guard (wasteCoef26 "1.2.1" 2 false false false false true true).1 == 100
-- Cat I life-support non-Top-50 MSW landfill -> 0.2 (20 hundredths) on row 1.2.1
#guard (wasteCoef26 "1.2.1" 1 true false false false true true).1 == 20
-- Cat I Top-50 non-life-support -> 2.0 (200 hundredths)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (wasteCoef26 "1.1.1" 1 false false true false true false).1 == 200

end KzGlobal.Y2026.Req100Env639Cat23
