import KzGlobal.Y2026.Subsoil
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.Global2.InputVocab

/-!
# Kazakhstan 2026: Solid-mineral MET and low-profitability subsoil deposit reduced rate (Tax Code 2025 art. 781)


Tax year in force: 2026 (with historical 31 December 2022 rate schedule from Tax Code 2017 art. 746 referenced by
Tax Code 2025 art. 781(2)).
Sub-national scope: republican tax (no regional, provincial, or municipal rate variation).

## Official sources (fetched and verified)
1. **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII** (in force 1 January 2026; revision
   verified as of 11.06.2026):
   - Held official copy: `global/y2026/workB/fetch/kz/tc2025.html.txt`
     (SHA-256 `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`).
   - Live Adilet RU: `https://old.adilet.zan.kz/rus/docs/K2500000214` (revisions 18.07.2025, 11.06.2026; fetched
     2026-12-04; SHA-256 `9d235c2caeeac559ed6929e7e1acbc3a3ef6d1eba2dec5676831e30c0062a513`).
   - Live Adilet KK: `https://old.adilet.zan.kz/kaz/docs/K2500000214` (fetched 2026-12-04; SHA-256
     `8dc3417d66eac55fff0058d10952b49e4957abd77a6fce90fff7e693bac38945`).
   - Operative text of art. 781(2) (RU):
     «В случае, если уровень рентабельности по месторождению (группе месторождений по одному контракту на
     недропользование, части месторождения), соответствующему критериям, определенным Правительством Республики
     Казахстан в соответствии с частью второй пункта 4 статьи 753 настоящего Кодекса, составляет 5 процентов и менее,
     недропользователь по добытым на таком месторождении (группе месторождений по одному контракту на недропользование,
     части месторождения) полезным ископаемым вправе применять ставки налога на добычу полезных ископаемых,
     установленные настоящим Кодексом по состоянию на 31 декабря 2022 года.»
   - Operative text of art. 781(2) (KK):
     «... 2022 жылғы 31 желтоқсандағы жағдай бойынша пайдалы қазбаларды өндіру салығының осы Кодексте белгіленген
     мөлшерлемелерін қолдануға құқылы.»
   - Statutory drafting note: Tax Code 2025 No. 214-VIII was enacted on 18 July 2025 and entered into force on
     1 January 2026, so it did not exist on 31 December 2022. The phrase «установленные настоящим Кодексом по
     состоянию на 31 декабря 2022 года» was carried over from Tax Code 2017 No. 120-VI art. 746(2) (as inserted by
     Law of 11.07.2022 No. 135-VII). Both interpretive modes are modelled via `met781ReferenceMode`:
     `"purposive_2017_code"` (default, applying Tax Code 2017 art. 746 rates as of 31.12.2022 per art. 781(2) and
     Government Resolution No. 1102 para 9) and `"literal_2025_code"` (no rates existed in Code No. 214-VIII on
     31.12.2022, falling back to art. 781(1) 2026 rates).
2. **Tax Code of the Republic of Kazakhstan of 25 December 2017 No. 120-VI, art. 746 as of 31 December 2022**:
   - Official Adilet archive (revision `21.12.2022`, final 2022 revision before 01.01.2023 Law No. 135-VII increases):
     `https://old.adilet.zan.kz/rus/archive/docs/K1700000120/21.12.2022` (fetched 2026-12-04; SHA-256
     `1497640faec846e8b9c326ee4af77a990dab0ee161796272a0fcc72494d0ca3f`).
   - Cross-checked against Law of 10.12.2020 No. 382-VI (`https://old.adilet.zan.kz/rus/docs/Z2000000382`, SHA-256
     `03cf1346a0e9a8061f3c6f99ba001bbe4b1d360b5babcc46e3fd77d99158b544`) and Law of 11.07.2022 No. 135-VII
     (`https://old.adilet.zan.kz/rus/docs/Z2200000135`, SHA-256
     `d3d75f0f482898382f711570344aea22b9ec28ffe3544ef707e7cccaf1521d14`).
3. **Government Resolution of the Republic of Kazakhstan of 18 December 2025 No. 1102** (in force 1 January 2026,
   issued under Tax Code 2025 art. 753(4)):
   - Official Adilet RU: `https://old.adilet.zan.kz/rus/docs/P2500001102` (fetched 2026-12-04; SHA-256
     `da6f762464cd8aadbc513f4a6d263cc44ef49f3a2ffb7c32b0e288b623c319ac`).
   - Criteria table: «5 % ≥ уровень рентабельности по месторождению» (self-assessed by the subsoil user; excludes
     common minerals / общераспространенные полезные ископаемые, para 2).
   - Notification rule (para 4–6): notification to authorised body with copy to local tax authority by 1 September
     (current year) or 1 September–1 December (upcoming year).
   - Profitability formula (para 8): «Рм = ЧДм / СГДм * 100 %», «ЧДм = НДм - КПНм + НДвс», «НДм = СГДм - Вм + Ктц»,
     excluding FX and interest income/expenses (para 7).
   - Para 9: «Ставки налога на добычу твердых полезных ископаемых (далее – НДПИ) для месторождения ... отнесенного
     ... к категории низкорентабельных, применяются в размере ставок НДПИ, установленных Налоговым кодексом по
     состоянию на 31 декабря 2022 года.»
4. **Republican Budget Law for 2026–2028 art. 7**: МРП on 1 January 2026 = 4,325 KZT (`Subsoil.mrp26`).

## Conditions and modelling status
- Entity is a legal person / subsoil user (`entity == company`): **modelled**.
- Non-artisanal subsoil user (art. 773(2) excludes `лицензия на старательство`): **input flag** (`metArtisanalLicense`).
- Mineral classification under art. 781(1) rows 1–13 and subparas 2–4 (uranium, gold, silver): **modelled**.
- Non-common solid minerals scope (Resolution No. 1102 para 2 excludes common minerals taxed under art. 786):
  **modelled** (only art. 781 solid minerals are covered; common minerals are out of scope).
- Deposit profitability <= 5% (art. 781(2), Resolution No. 1102 criteria & para 8 `Рм = ЧДм / СГДм * 100%`):
  **modelled** (direct `metProfitabilityBp` or computed from deposit/company gross income, taxable income/deductions,
  CIT, transfer-pricing adjustment, and related-party taxable income).
- Election by subsoil user («вправе применять», art. 781(2)): **input flag** (`metLowProfitElect`, default `true`).
- Timely notification to authorised body and tax authority (Resolution No. 1102 para 4–6): **input flag**
  (`metLowProfitNotified`, default `true`).
- Actual year-end compliance vs. recalculation at art. 781(1) rates (art. 781(2) para 2): **input flag**
  (`metActualCriteriaMet`, default `true`; `false` applies art. 781(1) 2026 rates).
- Cross-reference interpretation («настоящим Кодексом по состоянию на 31 декабря 2022 года»): **input flag**
  (`met781ReferenceMode`: `"purposive_2017_code"` default | `"literal_2025_code"`).
- Off-balance reserves 0% when not sold (art. 781(1) para 3–4): **input flag** (`metOffBalanceNotSold`).
- New commercial deposit 0% for 60 months with IRR <= 15% (art. 781(3), art. 782): **input flags**
  (`metNewDepositIrrLe15`, `metIrrBp`, `metCommercialStartAfter2022`, `metRightNotAlienated`, `metNotCarvedOut`,
  `metWithin60Months`).
- Technogenic mineral formations (TMO) 0.1 coefficient with separate accounting (art. 783): **input flags**
  (`metTmo`, `metTmoSeparateAccounting`).
- Coal 0.01 utility/energy/domestic coefficient (art. 781(1) para 2; excludes coking coal & anthracite in 2026):
  **input flag** (`metCoalUtility001`).
- Row 13 minimum floor `0.02 * МРП` per unit of volume (art. 781(1)(1) row 13): **modelled** when `metSolidVolume` > 0.
- Separate tax accounting across multiple contracts, FX/interest exclusion adjustments in para 7, and IRR cash-flow
  discounting schedule (para 11): **not modelled** (supplied via deposit-level input fields).

## Input keys (under `company`, or per object in `company.metSolidDeposits`; absent = no charge)
- `metSolidDeposits` (array of deposit objects) OR company-level keys when `metSolidMineral`, `metSolidValue`, or
  `metSolidVolume` is present.
- Per-deposit keys (unprefixed aliases also accepted inside `metSolidDeposits`):
  - `metSolidMineral` / `mineral`: mineral key (see `mineralTable` below; e.g. `"copper"`, `"ironOre"`, `"chromeOre"`,
    `"zinc"`, `"lead"`, `"gold"`, `"silver"`, `"uranium"`, `"platinum"`, `"palladium"`, `"aluminium"`, `"tin"`,
    `"nickel"`, `"vanadium"`, `"metalRawOther"`, `"cokingCoal"`, `"otherCoal"`, `"otherSolidMineral"`, etc.).
  - `metSolidValue` / `value` (KZT): art. 780 tax base (value of extracted solid mineral / mineral raw material).
    When omitted on the company-level shortcut (while `metSolidMineral` is present), defaults to company `revenue`
    (or `turnover`).
  - `metSolidVolume` / `volume`: physical volume units (used for art. 781(1)(1) row 13 minimum `0.02 * МРП` floor).
  - `metUraniumAnnualTonnes` / `uraniumAnnualTonnes`, `metUraniumPriceUsdLb` / `uraniumPriceUsdLb`: 2026 uranium scale.
  - `metGoldPriceUsdOz` / `goldPriceUsdOz`, `metSilverPriceUsdOz` / `silverPriceUsdOz`: 2026 exchange price scales.
  - `metProfitabilityBp` / `profitabilityBp` (Int, basis points where 5% = 500 bp; may be negative): direct deposit
    profitability override.
  - `metDepositGrossIncome` / `depositGrossIncome` (СГДм, default company `revenue` / `turnover`),
    `metDepositNetIncome` / `depositNetIncome` (ЧДм override),
    `metDepositTaxableIncome` / `depositTaxableIncome` (НДм, default company `profit`),
    `metDepositDeductions` / `depositDeductions` (Вм),
    `metDepositTpAdj` / `depositTpAdj` (Ктц),
    `metDepositCit` / `depositCit` (КПНм, default 20% of positive НДм),
    `metDepositRelatedTaxableIncome` / `depositRelatedTaxableIncome` (НДвс).
  - `metLowProfitElect` / `lowProfitElect` (Bool, default `true`): art. 781(2) taxpayer election.
  - `metLowProfitNotified` / `lowProfitNotified` (Bool, default `true`): Resolution No. 1102 para 4–6 notification.
  - `metActualCriteriaMet` / `actualCriteriaMet` (Bool, default `true`): art. 781(2) para 2 actual compliance.
  - `met781ReferenceMode` / `referenceMode` (String, default `"purposive_2017_code"`): `"purposive_2017_code"` |
    `"literal_2025_code"`.
  - `metArtisanalLicense` / `artisanalLicense` (Bool, default `false`): art. 773(2) exclusion.
  - `metOffBalanceNotSold` / `offBalanceNotSold` (Bool, default `false`): art. 781(1) para 3–4 0% rate.
  - `metNewDepositIrrLe15` / `newDepositIrrLe15` (Bool, default `false`), `metIrrBp` (default 1500),
    `metCommercialStartAfter2022` (default `true`), `metRightNotAlienated` (default `true`),
    `metNotCarvedOut` (default `true`), `metWithin60Months` (default `true`): art. 781(3) / art. 782 0% rate.
  - `metTmo` / `tmo` (Bool, default `false`), `metTmoSeparateAccounting` / `tmoSeparateAccounting` (Bool, default `true`):
    art. 783 coefficient 0.1.
  - `metCoalUtility001` / `coalUtility001` (Bool, default `false`): art. 781(1) para 2 coefficient 0.01 for non-coking
    coal, brown coal, and oil shale.
-/

namespace KzGlobal.Y2026.Req99Met781
open TaxKernel TaxKernel.Global KzGlobal.Y2026.Subsoil

/-! ## JSON helpers -/

private def boolOpt (j : Lean.Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

private def boolDef2 (j : Lean.Json) (k1 k2 : String) (d : Bool) : Bool :=
  match boolOpt j k1 with
  | some b => b
  | none => (boolOpt j k2).getD d

private def intOpt (j : Lean.Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    if n.exponent == 0 then some n.mantissa
    else some (intField j k 0)
  | _ => none

private def intDef2 (j : Lean.Json) (k1 k2 : String) (d : Int) : Int :=
  match intOpt j k1 with
  | some v => v
  | none => (intOpt j k2).getD d

private def strDef2 (j : Lean.Json) (k1 k2 : String) (d : String) : String :=
  let s1 := strField j k1
  if !s1.isEmpty then s1 else
  let s2 := strField j k2
  if !s2.isEmpty then s2 else d

private def has2 (j : Lean.Json) (k1 k2 : String) : Bool :=
  has j k1 || has j k2

/-! ## Rate tables: Tax Code 2025 art. 781(1) (2026) vs. Tax Code 2017 art. 746 (as of 31.12.2022) -/

/-- L057 (reviewer D6 2026-12-12): the art. 781 (1) row of a solid mineral, one constructor per row key of `minerals`
(was a String compared with literals such as "uranium"). The input's mineral text is read against the row names and
aliases (`lookupMineral`); text that matches no row is reported (`unknownMineralNotes`), never matched by text. -/
inductive KzMineral where
  | chromeOre | manganeseOre | ironOre | uranium | copper | zinc | lead | gold | silver | platinum | palladium | aluminium | tin | nickel | vanadium | metalRawOther | niobiumGroup | gallium | molybdenumGroup | dispersedOther | radiumThorium | lithiumGroup | rareEarth | cokingCoal | otherCoal | phosphorite | borates | potash | barite | talc | gypsum | sulfur | fluorite | wollastonite | shungite | graphite | preciousStones | ornamentalStones | technicalStones | otherSolidMineral
  deriving Repr, BEq, DecidableEq, Inhabited

def KzMineral.name : KzMineral → String
  | .chromeOre => "chromeOre"
  | .manganeseOre => "manganeseOre"
  | .ironOre => "ironOre"
  | .uranium => "uranium"
  | .copper => "copper"
  | .zinc => "zinc"
  | .lead => "lead"
  | .gold => "gold"
  | .silver => "silver"
  | .platinum => "platinum"
  | .palladium => "palladium"
  | .aluminium => "aluminium"
  | .tin => "tin"
  | .nickel => "nickel"
  | .vanadium => "vanadium"
  | .metalRawOther => "metalRawOther"
  | .niobiumGroup => "niobiumGroup"
  | .gallium => "gallium"
  | .molybdenumGroup => "molybdenumGroup"
  | .dispersedOther => "dispersedOther"
  | .radiumThorium => "radiumThorium"
  | .lithiumGroup => "lithiumGroup"
  | .rareEarth => "rareEarth"
  | .cokingCoal => "cokingCoal"
  | .otherCoal => "otherCoal"
  | .phosphorite => "phosphorite"
  | .borates => "borates"
  | .potash => "potash"
  | .barite => "barite"
  | .talc => "talc"
  | .gypsum => "gypsum"
  | .sulfur => "sulfur"
  | .fluorite => "fluorite"
  | .wollastonite => "wollastonite"
  | .shungite => "shungite"
  | .graphite => "graphite"
  | .preciousStones => "preciousStones"
  | .ornamentalStones => "ornamentalStones"
  | .technicalStones => "technicalStones"
  | .otherSolidMineral => "otherSolidMineral"

structure MineralSpec where
  key : KzMineral
  aliases : List String
  rowRef : String
  ruName : String
  rate2026Bp : Int
  rate2022Bp : Int
  hasMinFloor : Bool := false
  coal001Eligible2026 : Bool := false
deriving Repr, BEq

/-- Complete solid-mineral rate table comparing Tax Code 2025 art. 781(1) (2026) and Tax Code 2017 art. 746
(as of 31 December 2022). Rates are in basis points (1% = 100 bp, 0.01% = 1 bp).
Uranium, gold, and silver use dynamic 2026 schedules (`uraniumRate2026Bp`, `goldRate2026Bp`, `silverRate2026Bp`). -/
def mineralTable : List MineralSpec := [
  -- Row 1: Руды черных, цветных (2022: и радиоактивных) металлов
  { key := .chromeOre, aliases := ["chrome", "хромовая руда"], rowRef := "ст. 781 п. 1 подп. 1) стр. 1",
    ruName := "Хромовая руда (концентрат)", rate2026Bp := 2106, rate2022Bp := 1620 },
  { key := .manganeseOre, aliases := ["manganese", "марганцевая руда"], rowRef := "ст. 781 п. 1 подп. 1) стр. 1",
    ruName := "Марганцевая, железо-марганцевая руда (концентрат)", rate2026Bp := 325, rate2022Bp := 250 },
  { key := .ironOre, aliases := ["iron", "железная руда"], rowRef := "ст. 781 п. 1 подп. 1) стр. 1",
    ruName := "Железная руда (концентрат)", rate2026Bp := 364, rate2022Bp := 280 },
  -- Subpara 2 (2026) / Row 1 (2022): Уран
  { key := .uranium, aliases := ["U3O8", "уран"], rowRef := "ст. 781 п. 1 подп. 2)",
    ruName := "Уран (продуктивный раствор, шахтный метод)", rate2026Bp := 400, rate2022Bp := 1850 },
  -- Row 2 & Subparas 3-4: Металлы
  { key := .copper, aliases := ["Cu", "медь"], rowRef := "ст. 781 п. 1 подп. 1) стр. 2",
    ruName := "Медь", rate2026Bp := 855, rate2022Bp := 570 },
  { key := .zinc, aliases := ["Zn", "цинк"], rowRef := "ст. 781 п. 1 подп. 1) стр. 2",
    ruName := "Цинк", rate2026Bp := 1050, rate2022Bp := 700 },
  { key := .lead, aliases := ["Pb", "свинец"], rowRef := "ст. 781 п. 1 подп. 1) стр. 2",
    ruName := "Свинец", rate2026Bp := 1040, rate2022Bp := 800 },
  { key := .gold, aliases := ["Au", "золото"], rowRef := "ст. 781 п. 1 подп. 3)",
    ruName := "Золото", rate2026Bp := 750, rate2022Bp := 500 },
  { key := .silver, aliases := ["Ag", "серебро"], rowRef := "ст. 781 п. 1 подп. 4)",
    ruName := "Серебро", rate2026Bp := 750, rate2022Bp := 500 },
  { key := .platinum, aliases := ["Pt", "платина"], rowRef := "ст. 781 п. 1 подп. 1) стр. 2",
    ruName := "Платина, палладий", rate2026Bp := 650, rate2022Bp := 500 },
  { key := .palladium, aliases := ["Pd", "палладий"], rowRef := "ст. 781 п. 1 подп. 1) стр. 2",
    ruName := "Платина, палладий", rate2026Bp := 650, rate2022Bp := 500 },
  { key := .aluminium, aliases := ["aluminum", "Al", "алюминий"], rowRef := "ст. 781 п. 1 подп. 1) стр. 2",
    ruName := "Алюминий", rate2026Bp := 38, rate2022Bp := 25 },
  { key := .tin, aliases := ["Sn", "олово"], rowRef := "ст. 781 п. 1 подп. 1) стр. 2",
    ruName := "Олово", rate2026Bp := 390, rate2022Bp := 300 },
  { key := .nickel, aliases := ["Ni", "никель"], rowRef := "ст. 781 п. 1 подп. 1) стр. 2",
    ruName := "Никель", rate2026Bp := 780, rate2022Bp := 600 },
  -- Row 3: Минеральное сырье, содержащее металлы
  { key := .vanadium, aliases := ["V", "ванадий"], rowRef := "ст. 781 п. 1 подп. 1) стр. 3",
    ruName := "Ванадий", rate2026Bp := 520, rate2022Bp := 400 },
  { key := .metalRawOther, aliases := ["titanium", "magnesium", "cobalt", "tungsten", "bismuth", "antimony", "mercury", "arsenic"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 3",
    ruName := "Хром, титан, магний, кобальт, вольфрам, висмут, сурьма, ртуть, мышьяк и другие",
    rate2026Bp := 780, rate2022Bp := 600 },
  -- Row 4: Редкие металлы
  { key := .niobiumGroup, aliases := ["niobium", "lanthanum", "cerium", "zirconium"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 4", ruName := "Ниобий, лантан, церий, цирконий",
    rate2026Bp := 770, rate2022Bp := 770 },
  { key := .gallium, aliases := ["Ga", "галлий"], rowRef := "ст. 781 п. 1 подп. 1) стр. 4",
    ruName := "Галлий", rate2026Bp := 100, rate2022Bp := 100 },
  -- Row 5: Рассеянные металлы
  { key := .molybdenumGroup, aliases := ["molybdenum", "selenium", "tellurium", "молибден"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 5", ruName := "Селен, теллур, молибден",
    rate2026Bp := 700, rate2022Bp := 700 },
  { key := .dispersedOther, aliases := ["scandium", "germanium", "cadmium", "indium", "rhenium", "osmium"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 5",
    ruName := "Скандий, германий, рубидий, цезий, кадмий, индий, талий, гафний, рений, осмий",
    rate2026Bp := 600, rate2022Bp := 600 },
  -- Row 6: Радиоактивные металлы
  { key := .radiumThorium, aliases := ["radium", "thorium"], rowRef := "ст. 781 п. 1 подп. 1) стр. 6",
    ruName := "Радий, торий", rate2026Bp := 500, rate2022Bp := 500 },
  -- Row 7: Редкие металлы (Li/Be/Ta/Sr)
  { key := .lithiumGroup, aliases := ["lithium", "beryllium", "tantalum", "strontium", "литий"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 7", ruName := "Литий, бериллий, тантал, стронций",
    rate2026Bp := 770, rate2022Bp := 770 },
  -- Row 8: Редкоземельные металлы
  { key := .rareEarth, aliases := ["REE", "yttrium", "neodymium"], rowRef := "ст. 781 п. 1 подп. 1) стр. 8",
    ruName := "Редкоземельные металлы (празеодим ... иттрий)", rate2026Bp := 600, rate2022Bp := 600 },
  -- Row 9: Горючее, химическое и агрономическое минеральное сырье
  { key := .cokingCoal, aliases := ["anthracite", "коксующийся уголь", "антрацит"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 9", ruName := "Уголь каменный коксующийся, антрацит",
    rate2026Bp := 405, rate2022Bp := 270 },
  { key := .otherCoal, aliases := ["coal", "brownCoal", "oilShale", "уголь"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Уголь каменный (кроме коксующегося и антрацита), бурый уголь, горючие сланцы",
    rate2026Bp := 270, rate2022Bp := 270, coal001Eligible2026 := true },
  { key := .phosphorite, aliases := ["фосфориты"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Фосфориты", rate2026Bp := 400, rate2022Bp := 400 },
  { key := .borates, aliases := ["бораты"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Бораты, в том числе борный ангидрит", rate2026Bp := 350, rate2022Bp := 350 },
  { key := .potash, aliases := ["калийные соли"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Калийные и калийно-магниевые соли", rate2026Bp := 600, rate2022Bp := 600 },
  { key := .barite, aliases := ["барит"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Барит", rate2026Bp := 450, rate2022Bp := 450 },
  { key := .talc, aliases := ["тальк"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Тальк", rate2026Bp := 200, rate2022Bp := 200 },
  { key := .gypsum, aliases := ["гипс"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Гипс", rate2026Bp := 560, rate2022Bp := 560 },
  { key := .sulfur, aliases := ["sulphur", "сера"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Сера", rate2026Bp := 600, rate2022Bp := 600 },
  { key := .fluorite, aliases := ["флюориты"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Флюориты", rate2026Bp := 300, rate2022Bp := 300 },
  { key := .wollastonite, aliases := ["воластанит"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Воластанит", rate2026Bp := 350, rate2022Bp := 350 },
  { key := .shungite, aliases := ["шунгит"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Шунгит", rate2026Bp := 200, rate2022Bp := 200 },
  { key := .graphite, aliases := ["графит"], rowRef := "ст. 781 п. 1 подп. 1) стр. 9",
    ruName := "Графит и др.", rate2026Bp := 350, rate2022Bp := 350 },
  -- Rows 10-13: Камнесамоцветное сырье и прочее
  { key := .preciousStones, aliases := ["diamond", "emerald", "ruby", "sapphire"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 10", ruName := "Минеральное сырье, содержащее драгоценные камни",
    rate2026Bp := 1200, rate2022Bp := 1200 },
  { key := .ornamentalStones, aliases := ["jade", "jasper", "malachite"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 11", ruName := "Минеральное сырье, содержащее поделочные камни",
    rate2026Bp := 350, rate2022Bp := 350 },
  { key := .technicalStones, aliases := ["asbestos", "mica", "corundum"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 12", ruName := "Минеральное сырье, содержащее технические камни",
    rate2026Bp := 200, rate2022Bp := 200 },
  { key := .otherSolidMineral, aliases := ["other", "прочее"],
    rowRef := "ст. 781 п. 1 подп. 1) стр. 13",
    ruName := "Прочее нерудное минеральное сырье, не являющееся общераспространенным полезным ископаемым",
    rate2026Bp := 470, rate2022Bp := 470, hasMinFloor := true }
]

/-- L057 (reviewer D15 2026-12-12): a row key from its name, lower-cased (the inverse of `KzMineral.name`, written out). -/
def KzMineral.ofLowerName? : String → Option KzMineral
  | "chromeore" => some .chromeOre
  | "manganeseore" => some .manganeseOre
  | "ironore" => some .ironOre
  | "uranium" => some .uranium
  | "copper" => some .copper
  | "zinc" => some .zinc
  | "lead" => some .lead
  | "gold" => some .gold
  | "silver" => some .silver
  | "platinum" => some .platinum
  | "palladium" => some .palladium
  | "aluminium" => some .aluminium
  | "tin" => some .tin
  | "nickel" => some .nickel
  | "vanadium" => some .vanadium
  | "metalrawother" => some .metalRawOther
  | "niobiumgroup" => some .niobiumGroup
  | "gallium" => some .gallium
  | "molybdenumgroup" => some .molybdenumGroup
  | "dispersedother" => some .dispersedOther
  | "radiumthorium" => some .radiumThorium
  | "lithiumgroup" => some .lithiumGroup
  | "rareearth" => some .rareEarth
  | "cokingcoal" => some .cokingCoal
  | "othercoal" => some .otherCoal
  | "phosphorite" => some .phosphorite
  | "borates" => some .borates
  | "potash" => some .potash
  | "barite" => some .barite
  | "talc" => some .talc
  | "gypsum" => some .gypsum
  | "sulfur" => some .sulfur
  | "fluorite" => some .fluorite
  | "wollastonite" => some .wollastonite
  | "shungite" => some .shungite
  | "graphite" => some .graphite
  | "preciousstones" => some .preciousStones
  | "ornamentalstones" => some .ornamentalStones
  | "technicalstones" => some .technicalStones
  | "othersolidmineral" => some .otherSolidMineral
  | _ => none

/-- L057 (reviewer D15): the input's mineral text (case and outer spaces ignored) read into a row key: its name, else
an alias of a row. A text that is neither is not read (`none`) and is reported under `"assumedInputs"` (`mineralNotes`). -/
def KzMineral.ofText (s : String) : Option KzMineral :=
  let low := s.trimAscii.toString.toLower
  match KzMineral.ofLowerName? low with
  | some k => some k
  | none => (mineralTable.find? fun m => m.aliases.any fun a => a.toLower == low).map (·.key)

/-- The art. 781 (1) row of the input's mineral text, by its typed key. -/
def lookupMineral (s : String) : Option MineralSpec :=
  (KzMineral.ofText s).bind fun k => mineralTable.find? (·.key == k)

/-- The reader before L057 (D15): the first row whose printed name or an alias is the text; kept for the `#guard`s
that check the typed reader against it. -/
def lookupMineralByText (s : String) : Option MineralSpec :=
  let low := s.trimAscii.toString.toLower
  mineralTable.find? fun m =>
    m.key.name.toLower == low || m.aliases.any fun a => a.toLower == low

-- provenance: property (L057 reviewer D15: the typed reader inverts the names, the row keys are unique, and it gives the row the text reader gave on every row name and alias, in any case, and on unknown texts)
#guard [.chromeOre, .manganeseOre, .ironOre, .uranium, .copper, .zinc, .lead, .gold, .silver, .platinum, .palladium, .aluminium, .tin, .nickel, .vanadium, .metalRawOther, .niobiumGroup, .gallium, .molybdenumGroup, .dispersedOther, .radiumThorium, .lithiumGroup, .rareEarth, .cokingCoal, .otherCoal, .phosphorite, .borates, .potash, .barite, .talc, .gypsum, .sulfur, .fluorite, .wollastonite, .shungite, .graphite, .preciousStones, .ornamentalStones, .technicalStones, .otherSolidMineral].all fun k => KzMineral.ofLowerName? k.name.toLower == some k
#guard (mineralTable.map (·.key)).eraseDups.length == mineralTable.length
#guard (mineralTable.flatMap fun m => m.key.name :: m.aliases).all fun t =>
  lookupMineral t == lookupMineralByText t && lookupMineral t.toUpper == lookupMineralByText t.toUpper && lookupMineral (" " ++ t ++ " ") == lookupMineralByText (" " ++ t ++ " ")
#guard ["", "unobtainium", "Copper ore", "gold "].all fun t => lookupMineral t == lookupMineralByText t

/-- Tax Code 2025 art. 781(1)(2): uranium 2026 rate (bp) by annual volume (tonnes U3O8) plus price surcharge (USD/lb). -/
def uraniumRate2026Bp (annualTonnes priceUsdLb : Int) : Int :=
  let volBp :=
    if annualTonnes ≤ 500 then 400
    else if annualTonnes ≤ 1000 then 600
    else if annualTonnes ≤ 2000 then 900
    else if annualTonnes ≤ 3000 then 1200
    else if annualTonnes ≤ 4000 then 1500
    else 1800
  let priceAddBp :=
    if priceUsdLb ≤ 70 then 0
    else if priceUsdLb ≤ 80 then 50
    else if priceUsdLb ≤ 90 then 100
    else if priceUsdLb ≤ 100 then 150
    else if priceUsdLb ≤ 110 then 200
    else 250
  volBp + priceAddBp

/-- Tax Code 2025 art. 781(1)(3): gold 2026 rate (bp) by average exchange price (USD per troy oz). -/
def goldRate2026Bp (priceUsdOz : Int) : Int :=
  if priceUsdOz ≤ 2800 then 750
  else if priceUsdOz ≤ 3000 then 800
  else if priceUsdOz ≤ 3200 then 850
  else if priceUsdOz ≤ 3400 then 900
  else if priceUsdOz ≤ 3600 then 950
  else if priceUsdOz ≤ 3800 then 1000
  else 1100

/-- Tax Code 2025 art. 781(1)(4): silver 2026 rate (bp) by average exchange price (USD per troy oz). -/
def silverRate2026Bp (priceUsdOz : Int) : Int :=
  if priceUsdOz ≤ 28 then 750
  else if priceUsdOz ≤ 30 then 800
  else if priceUsdOz ≤ 32 then 850
  else if priceUsdOz ≤ 34 then 900
  else if priceUsdOz ≤ 36 then 950
  else if priceUsdOz ≤ 38 then 1000
  else 1100

/-- Dynamic 2026 base rate (bp) under art. 781(1) for a given mineral and deposit JSON. -/
def rate2026For (m : MineralSpec) (j : Lean.Json) : Int :=
  if m.key == .uranium then
    uraniumRate2026Bp
      (pos (intDef2 j "metUraniumAnnualTonnes" "uraniumAnnualTonnes" 0))
      (pos (intDef2 j "metUraniumPriceUsdLb" "uraniumPriceUsdLb" 0))
  else if m.key == .gold then
    goldRate2026Bp (pos (intDef2 j "metGoldPriceUsdOz" "goldPriceUsdOz" 0))
  else if m.key == .silver then
    silverRate2026Bp (pos (intDef2 j "metSilverPriceUsdOz" "silverPriceUsdOz" 0))
  else
    m.rate2026Bp

/-! ## Profitability assessment (Government Resolution of RK of 18 Dec 2025 No. 1102, para 8 & Criteria) -/

structure ProfitabilityInfo where
  hasData : Bool
  isLowProfit : Bool
  profitabilityBp : Int
  basisNote : String
deriving Repr, BEq

def companyRevenue (g : CanonGlobal) : Int :=
  match intOpt (cj g) "revenue" with
  | some v => pos v
  | none => pos g.company.turnover

def companyProfit (g : CanonGlobal) : Int :=
  match intOpt (cj g) "profit" with
  | some v => v
  | none => g.company.profit

/-- Compute deposit profitability `Рм = ЧДм / СГДм * 100%` (Resolution No. 1102 para 8), where
`ЧДм = НДм - КПНм + НДвс` and `НДм = СГДм - Вм + Ктц`. Uses exact rational comparison `20 * ЧДм ≤ СГДм`
to avoid rounding boundary error at 5.00%. -/
def assessProfitability (g : CanonGlobal) (j : Lean.Json) : ProfitabilityInfo :=
  if has2 j "metProfitabilityBp" "profitabilityBp" then
    let bp := intDef2 j "metProfitabilityBp" "profitabilityBp" 0
    { hasData := true, isLowProfit := bp ≤ 500, profitabilityBp := bp,
      basisNote := s!"прямой ввод рентабельности {bp} bp (критерий <= 500 bp / 5%)" }
  else
    let sgd :=
      if has2 j "metDepositGrossIncome" "depositGrossIncome" then
        pos (intDef2 j "metDepositGrossIncome" "depositGrossIncome" 0)
      else companyRevenue g
    if sgd ≤ 0 then
      { hasData := false, isLowProfit := false, profitabilityBp := 0,
        basisNote := "СГДм <= 0 (нет данных для расчета рентабельности)" }
    else
      let chd :=
        if has2 j "metDepositNetIncome" "depositNetIncome" then
          intDef2 j "metDepositNetIncome" "depositNetIncome" 0
        else
          let nd :=
            if has2 j "metDepositTaxableIncome" "depositTaxableIncome" then
              intDef2 j "metDepositTaxableIncome" "depositTaxableIncome" 0
            else if has2 j "metDepositDeductions" "depositDeductions" then
              sgd - pos (intDef2 j "metDepositDeductions" "depositDeductions" 0)
                + intDef2 j "metDepositTpAdj" "depositTpAdj" 0
            else companyProfit g
          let kpn :=
            if has2 j "metDepositCit" "depositCit" then
              pos (intDef2 j "metDepositCit" "depositCit" 0)
            else if nd > 0 then divR .halfUp (2000 * nd) BP else 0
          let ndRelated := intDef2 j "metDepositRelatedTaxableIncome" "depositRelatedTaxableIncome" 0
          nd - kpn + ndRelated
      let bp := divR .halfUp (chd * BP) sgd
      let qualifies := chd * 20 ≤ sgd
      { hasData := true, isLowProfit := qualifies, profitabilityBp := bp,
        basisNote := s!"ПП РК № 1102 п. 8: ЧДм={chd} / СГДм={sgd} = {bp} bp (критерий <= 5%)" }

/-! ## Tax calculation per deposit -/

inductive RefMode where
  | purposive2017Code
  | literal2025Code
deriving Repr, BEq

def parseRefMode (j : Lean.Json) : RefMode :=
  let s := (strDef2 j "met781ReferenceMode" "referenceMode" "purposive_2017_code").trimAscii.toString.toLower
  if s == "literal_2025_code" || s == "literal" then .literal2025Code else .purposive2017Code

structure DepositOutcome where
  base : Int
  due : Int
  appliedRateBp : Int
  rate2026Bp : Int
  rate2022Bp : Int
  deltaVs2026 : Int
  prof : ProfitabilityInfo
  usedLowProfit2022 : Bool
  literalDefectTriggered : Bool
  statuteNote : String
deriving Repr, BEq

/-- Compute MET for one solid-mineral deposit object under Tax Code 2025 art. 781–783 and Resolution No. 1102. -/
def computeDeposit (g : CanonGlobal) (isCompanyShortcut : Bool) (m : MineralSpec) (j : Lean.Json) : DepositOutcome :=
  let base :=
    if has2 j "metSolidValue" "value" then
      pos (intDef2 j "metSolidValue" "value" 0)
    else if isCompanyShortcut then
      companyRevenue g
    else 0
  let vol := pos (intDef2 j "metSolidVolume" "volume" 0)
  let r26 := rate2026For m j
  let r22 := m.rate2022Bp
  let prof := assessProfitability g j
  let artisanal := boolDef2 j "metArtisanalLicense" "artisanalLicense" false
  let offBalanceZero := boolDef2 j "metOffBalanceNotSold" "offBalanceNotSold" false
  let newIrrFlag := boolDef2 j "metNewDepositIrrLe15" "newDepositIrrLe15" false
  let irrBp := intDef2 j "metIrrBp" "irrBp" 1500
  let newIrrQualifies :=
    newIrrFlag && irrBp ≤ 1500
      && boolDef2 j "metCommercialStartAfter2022" "commercialStartAfter2022" true
      && boolDef2 j "metRightNotAlienated" "rightNotAlienated" true
      && boolDef2 j "metNotCarvedOut" "notCarvedOut" true
      && boolDef2 j "metWithin60Months" "within60Months" true
  let elect := boolDef2 j "metLowProfitElect" "lowProfitElect" true
  let notified := boolDef2 j "metLowProfitNotified" "lowProfitNotified" true
  let actualMet := boolDef2 j "metActualCriteriaMet" "actualCriteriaMet" true
  let refMode := parseRefMode j
  let tmo := boolDef2 j "metTmo" "tmo" false && boolDef2 j "metTmoSeparateAccounting" "tmoSeparateAccounting" true
  let coal001 := boolDef2 j "metCoalUtility001" "coalUtility001" false && m.coal001Eligible2026

  let lowProfitEligible := prof.hasData && prof.isLowProfit && elect && notified && actualMet
  let (chosenRateBp, used2022, literalDefect, rateReason) :=
    if artisanal then
      (0, false, false, "ст. 773 п. 2: лицензия на старательство исключена из плательщиков НДПИ (0%)")
    else if offBalanceZero then
      (0, false, false, "ст. 781 п. 1 ч. 3–4: забалансовые запасы без реализации — ставка 0%")
    else if newIrrQualifies then
      (0, false, false, s!"ст. 781 п. 3 / ст. 782: новое месторождение (начало после 31.12.2022, IRR {irrBp} bp <= 15%, 60 мес.) — ставка 0%")
    else if lowProfitEligible then
      match refMode with
      | .purposive2017Code =>
        (r22, true, false,
         s!"ст. 781 п. 2 (телеологическое применение -> НК 2017 ст. 746 на 31.12.2022, ПП РК № 1102 п. 9): низкорентабельное месторождение ({prof.basisNote}) — ставка {r22} bp вместо ставки 2026 г. {r26} bp")
      | .literal2025Code =>
        (r26, false, true,
         s!"ст. 781 п. 2 (буквальное прочтение: НК 2025 № 214-VIII не существовал на 31.12.2022 -> возврат к ставкам 2026 г. ст. 781 п. 1): {r26} bp вместо ставки НК 2017 на 31.12.2022 {r22} bp ({prof.basisNote})")
    else
      let whyNo2022 :=
        if !prof.hasData then "нет данных по рентабельности"
        else if !prof.isLowProfit then s!"рентабельность > 5% ({prof.basisNote})"
        else if !elect then "недропользователь не выбрал льготную ставку"
        else if !notified then "не подано уведомление по ПП РК № 1102 п. 4–6"
        else "ст. 781 п. 2 ч. 2: фактическое несоответствие критериям низкорентабельности — перерасчет по ставкам ст. 781 п. 1"
      (r26, false, false, s!"ст. 781 п. 1 (2026): ставка {r26} bp ({whyNo2022})")

  let calcTax (rateBp : Int) : Int :=
    if rateBp == 0 || base == 0 then 0
    else
      let adValorem := divR .halfUp (rateBp * base) BP
      let withFloor :=
        if m.hasMinFloor && vol > 0 then
          max adValorem (divR .halfUp (2 * mrp26 * vol) 100)
        else adValorem
      let afterCoal := if coal001 then divR .halfUp withFloor 100 else withFloor
      if tmo then divR .halfUp afterCoal 10 else afterCoal

  let due := calcTax chosenRateBp
  let due2026 := if artisanal || offBalanceZero || newIrrQualifies then 0 else calcTax r26
  let coeffNote :=
    (if coal001 then "; ст. 781 п. 1 ч. 2: коэфф. 0,01 для некоксующегося угля" else "")
      ++ (if tmo then "; ст. 783: коэфф. 0,1 для ТМО при раздельном учете" else "")
      ++ (if m.hasMinFloor && vol > 0 then s!"; минимум 0,02 МРП ({mrp26}) x {vol}" else "")
  { base := base,
    due := due,
    appliedRateBp := chosenRateBp,
    rate2026Bp := r26,
    rate2022Bp := r22,
    deltaVs2026 := due2026 - due,
    prof := prof,
    usedLowProfit2022 := used2022,
    literalDefectTriggered := literalDefect,
    statuteNote := s!"Налоговый кодекс 2025 № 214-VIII {m.rowRef} ({m.ruName}); {rateReason}{coeffNote}" }

/-! ## Family integration (OECD 5120, matching Subsoil.met oil MET) -/

def metSolidName : String := "Налог на добычу полезных ископаемых (твердые полезные ископаемые)"

def hasSolidTrigger (j : Lean.Json) : Bool :=
  has2 j "metSolidMineral" "mineral" || has2 j "metSolidValue" "value" || has2 j "metSolidVolume" "volume"

def solidDeposits (g : CanonGlobal) : List (Lean.Json × Bool) :=
  if g.entity != .company then [] else
  let arr := (TaxKernel.K.«metSolidDeposits».arr (cj g)).toList
  if !arr.isEmpty then arr.map fun j => (j, false)
  else if hasSolidTrigger (cj g) then [(cj g, true)]
  else []

def charges (g : CanonGlobal) : List Charge :=
  (solidDeposits g).zipIdx.flatMap fun ((j, isShortcut), i) =>
    let mineralKey := strDef2 j "metSolidMineral" "mineral" ""
    match lookupMineral mineralKey with
    | none => []
    | some m =>
      let res := computeDeposit g isShortcut m j
      if res.base == 0 && res.due == 0 then []
      else
        [charge .goodsOther metSolidName res.base id (fun _ => res.due)
          (event := s!"deposit {i + 1} ({m.key.name})")
          (statute := res.statuteNote)]

def family : Family :=
  { name := "5120 налог на добычу полезных ископаемых (твердые полезные ископаемые, ст. 781, 2026)",
    covers := [],
    run := fun _ g _ => charges g }

/-- L057 (reviewer D15): each deposit's mineral text that reads as no art. 781 (1) row, for `"assumedInputs"`. -/
def mineralNotes (g : CanonGlobal) : List String :=
  (solidDeposits g).zipIdx.filterMap fun ((j, isShortcut), i) =>
    let mk := strDef2 j "metSolidMineral" "mineral" ""
    vocabNote (if isShortcut then "company.metSolidMineral" else s!"company.metSolidDeposits[{i}].metSolidMineral")
      "the art. 781 (1) mineral rows" mk (KzMineral.ofText mk).isSome

def unsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  let deps := solidDeposits g
  if deps.isEmpty then [] else
  let unknownNotes := deps.zipIdx.filterMap fun ((j, _), i) =>
    let mk := strDef2 j "metSolidMineral" "mineral" ""
    if (lookupMineral mk).isNone then
      some s!"5120 НДПИ (ТПИ, ст. 781): deposit {i + 1} mineral key '{mk}' did not match art. 781(1) rows 1–13 or subparas 2–4"
    else none
  let defectNotes := deps.zipIdx.filterMap fun ((j, isShortcut), i) =>
    let mk := strDef2 j "metSolidMineral" "mineral" ""
    match lookupMineral mk with
    | none => none
    | some m =>
      let res := computeDeposit g isShortcut m j
      if res.literalDefectTriggered then
        some s!"5120 НДПИ (ТПИ, ст. 781 п. 2): deposit {i + 1} ({m.key.name}) literal_2025_code mode applied art. 781(1) 2026 rate ({res.rate2026Bp} bp) because Tax Code 2025 No. 214-VIII did not exist on 31.12.2022; Tax Code 2017 art. 746 rate on 31.12.2022 was {res.rate2022Bp} bp"
      else none
  unknownNotes ++ defectNotes

/-! ## Verification checks (hand figures from Tax Code 2025 art. 781, Tax Code 2017 art. 746, Resolution No. 1102) -/

-- Exact 2026 vs. 31.12.2022 rate verification across key affected minerals
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lookupMineral "copper").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (855, 570)
#guard (lookupMineral "chromeOre").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (2106, 1620)
#guard (lookupMineral "ironOre").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (364, 280)
#guard (lookupMineral "manganeseOre").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (325, 250)
#guard (lookupMineral "zinc").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (1050, 700)
#guard (lookupMineral "lead").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (1040, 800)
#guard (lookupMineral "platinum").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (650, 500)
#guard (lookupMineral "aluminium").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (38, 25)
#guard (lookupMineral "tin").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (390, 300)
#guard (lookupMineral "nickel").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (780, 600)
#guard (lookupMineral "vanadium").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (520, 400)
#guard (lookupMineral "cokingCoal").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (405, 270)
#guard (lookupMineral "otherCoal").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (270, 270)
#guard (lookupMineral "otherSolidMineral").map (fun m => (m.rate2026Bp, m.rate2022Bp)) == some (470, 470)

-- Dynamic 2026 schedules: uranium, gold, silver
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uraniumRate2026Bp 500 70 == 400
#guard uraniumRate2026Bp 501 71 == 650
#guard uraniumRate2026Bp 2500 95 == 1350
#guard uraniumRate2026Bp 4500 115 == 2050
#guard goldRate2026Bp 2800 == 750
#guard goldRate2026Bp 3500 == 950
#guard goldRate2026Bp 3900 == 1100
#guard silverRate2026Bp 28 == 750
#guard silverRate2026Bp 35 == 950
#guard silverRate2026Bp 39 == 1100

-- Hand figure checks on exact KZT amounts for 500,000,000 KZT value:
-- Copper: 2026 8.55% = 42,750,000 KZT; 31.12.2022 5.70% = 28,500,000 KZT; delta = 14,250,000 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (855 * 500000000) BP == 42750000
#guard divR .halfUp (570 * 500000000) BP == 28500000
-- Chrome ore: 2026 21.06% = 105,300,000 KZT; 31.12.2022 16.20% = 81,000,000 KZT
#guard divR .halfUp (2106 * 500000000) BP == 105300000
#guard divR .halfUp (1620 * 500000000) BP == 81000000
-- Row 13 minimum floor: 0.02 * 4325 = 86.5 KZT/unit -> 1000 units = 86,500 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (2 * mrp26 * 1000) 100 == 86500

end KzGlobal.Y2026.Req99Met781
