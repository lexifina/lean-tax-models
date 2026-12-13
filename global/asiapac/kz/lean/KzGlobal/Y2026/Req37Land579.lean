import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead
import KzGlobal.FamilyIds

/-!
# Kazakhstan 2026: Corporate land tax — base and rate rules for aerodromes and airport terminals (art. 579(3))

Sources (Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII, in force 1 January 2026 per art. 848(1)):
* Russian official text: `https://old.adilet.zan.kz/rus/docs/K2500000214`, held copy
  `global/y2026/workB/fetch/kz/tc2025.html.txt`
  (SHA-256 `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`).
* Kazakh official text: `https://old.adilet.zan.kz/kaz/docs/K2500000214`
  (fetched 2026-12-04, SHA-256 `1b08caebfacf9774707635b268f5d4322c8d1ef1a8b9b55b31a34608c17454bf`;
  matches held DOCX `KZ-TaxCode2025-KK.docx`, SHA-256 `9b0c43b08803cb2599f0f449f17bc1bbba9b12bd630c6f46efad81bbd47e8aff`).

## Provisions (tax year 2026)
* **ст. 571 п. 1, 3, 4 (taxpayers and non-taxpayers)**:
  - Taxpayers hold land plots by ownership, permanent land use, or primary gratuitous temporary land use.
  - Non-taxpayers (п. 3): (1) peasant/farm-household special tax regime on qualifying farm land,
    (2) state institutions and public secondary schools («государственные учреждения и государственные учебные заведения среднего образования»),
    (3) state enterprises of correctional institutions, (4) religious associations.
    Per п. 4, (3) and (4) are taxpayers on land transferred into use, trust management, or lease.
* **ст. 575 (tax base)**: «Налоговой базой для определения земельного налога является площадь земельного участка и (или) земельной доли.»
  Area in m² (art. 577) or hectares = m² / 10 000 (art. 578).
* **ст. 577 (settlement land base rates, KZT/m²)**:
  - Column 3 (land other than housing fund) and Column 4 (land under housing fund) for 26 named categories
    plus other cities of regional significance (85 % of regional centre col 3; 0.39 KZT/m² col 4) and
    other cities of district significance (75 % of regional centre col 3; 0.19 KZT/m² col 4).
* **ст. 578 п. 1 (industrial, transport, communications, defence land outside settlements, KZT/ha)**:
  - 102-row schedule by soil bonitet points `0..100` and `> 100` (5 790.00 KZT/ha; e.g. bonitet 47 = 2 340.22 KZT/ha,
    bonitet 50 = 2 582.34 KZT/ha).
* **ст. 579 п. 1–2 (industrial land inside settlements, general)**:
  - п. 1: general industrial land (including mines, quarries) inside settlements, excluding art. 579(3) and art. 581,
    is taxed at art. 577 base rates with art. 582(1).
  - п. 2: maslikhat reduction on such industrial land (excluding art. 579(3) and art. 581), including the art. 582(1)
    reduction, cannot exceed 30 % of the base rate (`rateAdjustBp` clamped to `[7000, 15000]`).
* **ст. 579 п. 3 (aerodromes and airports inside settlements — bilingual text discrepancy)**:
  - **ч. 1 (aerodromes inside settlements)**:
    RU: «Земли промышленности, расположенные в черте населенного пункта, занятые аэродромами, облагаются налогом
    по базовым ставкам, установленным статьей 578 настоящего Кодекса, с учетом условий пункта 1 статьи 582 настоящего Кодекса.»
    KK: «Елдi мекен шегiнде орналасқан, әуеайлақтар алып жатқан өнеркәсiп жерiне осы Кодекстiң 582-бабы 1-тармағының
    талаптары ескерiле отырып, осы Кодекстiң 578-бабында белгiленген базалық мөлшерлемелер бойынша салық салынады.»
    -> Both texts apply **art. 578** per-hectare bonitet rates with art. 582(1) (±50 %, `[5000, 15000]` bp).
  - **ч. 2 (airports excluding aerodromes / airport terminals inside settlements)**:
    RU: «Земли промышленности, расположенные в черте населенного пункта, занятые аэропортами, за исключением земель,
    занятых аэродромами, облагаются налогом по базовым ставкам, установленным **статьей 577** настоящего Кодекса,
    с учетом условий пункта 1 статьи 582 настоящего Кодекса.» -> **art. 577** per-m² settlement rates (±50 %).
    KK: «Әуеайлақтар алып жатқан жердi қоспағанда, елдi мекен шегiнде орналасқан, әуежайлар алып жатқан өнеркәсiп жерiне
    осы Кодекстiң 582-бабы 1-тармағының талаптары ескерiле отырып, осы Кодекстiң **578-бабында** белгiленген базалық
    мөлшерлемелер бойынша салық салынады.» -> Kazakh official text cites **art. 578** per-hectare bonitet rates (±50 %).
    Default is the Russian text (`statuteLanguage = "ru"` -> art. 577); setting `statuteLanguage = "kk"` or `useKazakhText = true`
    applies the Kazakh text (art. 578). In both cases an `unsupported` note records the bilingual text conflict.
  - **ч. 3**: defines aerodrome as land prepared and equipped for aircraft takeoff, landing, taxiing, parking, and servicing.
* **ст. 582 (adjustments and coefficients)**:
  - п. 1: local maslikhat may raise or lower art. 577 / art. 578 base rates by up to 50 % (`rateAdjustBp` in `[5000, 15000]`).
  - п. 2: coefficient 0 (`"zero"`) for disability orgs, SEZ priority orgs, investment priority projects, investment agreement parties, SEZ/IZ managers.
  - п. 3: coefficient 0.1 (`"tenth"`) for children's health institutions, state forestry/fish-breeding enterprises, medical-production enterprises, qualifying tech parks, qualifying NPOs, social-sphere organisations (art. 15(2)).
  - п. 4: coefficient 0 (п. 2(1)) and 0.1 (п. 3(4)) are lost on leased/commercial-use land unless income goes to the state budget.
* **ст. 583–584 (calculation per plot, co-ownership, partial-year ownership)**:
  - п. 1 art. 583: tax computed separately for each plot.
  - п. 8 art. 583: proportional to co-ownership share (`ownershipShareBp`, 0..10000, default 10000).
  - п. 9 art. 583: condominium land shares (`condoDwelling` -> col 4; `condoNonResidential` -> col 3).
  - ст. 583 п. 2–3, ст. 584 п. 2: proportional to actual months held (`monthsHeld`, 0..12, default 12).

## Provision Conditions Coverage
* Entity is legal person (`entity == "company"`): **modelled**.
* Art. 571(3)-(4) non-taxpayer categories & lease override: **input flag** (`landTaxExemptEntity`, `landLeasedOut`).
* Art. 573(2) non-taxable public/road/mothballed plots: **not modelled** (omit from `landPlots` / area inputs).
* Art. 577 settlement & regional-centre table (all 26 + 2 derived categories, cols 3 & 4): **modelled**.
* Art. 578(1) bonitet schedule (0..100 and >100): **modelled**.
* Art. 579(1)-(2) regular industrial land inside settlement with 30 % max reduction cap (`7000..15000` bp): **modelled**.
* Art. 579(3) para 1 aerodromes inside settlements (art. 578 rates, ±50 %): **modelled**.
* Art. 579(3) para 2 airport terminals / airports excl. aerodromes inside settlements (RU art. 577 vs KK art. 578, ±50 %): **modelled** with language selector (`statuteLanguage` / `useKazakhText`) and `unsupported` notice.
* Art. 582(1) maslikhat ±50 % adjustment: **input flag** (`rateAdjustBp`, default 10000).
* Art. 582(2)-(4) coefficients 0 / 0.1 and lease disqualification: **input flag** (`landTaxCoefficient`, `landCoefLeaseDisqualified`).
* Art. 583(8) co-ownership share and arts. 583(2)-(3)/584(2) partial-year months: **input flag** (`ownershipShareBp`, `monthsHeld`).
* Agricultural land (art. 576), parking/garages/unused land penalties (arts. 580-581), advance-payment instalments (art. 584): **not modelled**.

## Inputs (all optional, under `company`)
* `landPlots` (Array of plot objects): each object accepts:
  - `kind` (String): `"aerodrome"`, `"aerodromeOutside"`, `"airport"`, `"airportTerminal"`, `"airportOutside"`,
    `"industrialOutside"`, `"industrialInSettlement"`, `"settlement"`, `"housing"`,
    `"condoNonResidential"`, `"condoDwelling"`.
  - `areaM2` (Int, m²): plot area (`<= 0` yields 0 tax).
  - `settlement` (String): key from art. 577 table (e.g. `"Almaty"`, `"Astana"`, `"Shymkent"`, ..., `"otherRegionCity"`, `"otherDistrictCity"`, `"Posyolok"`, `"Village"`).
  - `regionalCentre` (String): regional centre key when `settlement` is `"otherRegionCity"` or `"otherDistrictCity"`.
  - `bonitet` (Int): soil bonitet score (`0..100`, `> 100` uses >100 rate).
  - `outsideSettlement` (Bool, default `false`): if `true`, treats `"aerodrome"` / `"airport"` / `"airportTerminal"` as outside settlement (art. 578(1)).
  - `rateAdjustBp` (Int, default `10000`): maslikhat adjustment in bp (clamped `[5000, 15000]`, or `[7000, 15000]` for `"industrialInSettlement"` per art. 579(2)).
  - `landTaxCoefficient` (String, default `""`): `"zero"` (0, art. 582(2)), `"tenth"` (0.1, art. 582(3)), or default `1.0`.
  - `landCoefLeaseDisqualified` (Bool, default `false`): art. 582(4) loss of 0 / 0.1 coefficient on leased land.
  - `landLeasedOut` (Bool, default `false`): art. 571(4) lease override for exempt entities.
  - `statuteLanguage` (String, default `"ru"`): `"ru"` (Russian official text, art. 577 for art. 579(3) para 2) or `"kk"` (Kazakh official text, art. 578 for art. 579(3) para 2).
  - `useKazakhText` (Bool, default `false`): alias for `statuteLanguage = "kk"`.
  - `ownershipShareBp` (Int, default `10000`, clamped `0..10000`): art. 583(8) co-ownership share.
  - `monthsHeld` (Int, default `12`, clamped `0..12`): arts. 583(2)-(3), 584(2) months held in 2026.
* Top-level convenience keys on `company` (appended as synthetic plots when > 0):
  - `aerodromeAreaM2` (Int, m²): aerodrome land area.
  - `airportTerminalAreaM2` / `airportAreaM2` (Int, m²): airport terminal (non-aerodrome) land area.
  - `landSettlement` / `settlement` (String), `landRegionalCentre` / `regionalCentre` (String),
    `landBonitet` / `bonitet` (Int), `landOutsideSettlement` (Bool), `landRateAdjustBp` (Int, default `10000`),
    `landTaxCoefficient` (String), `landCoefLeaseDisqualified` (Bool),
    `landStatuteLanguage` / `statuteLanguage` (String), `useKazakhText` (Bool),
    `landOwnershipShareBp` (Int, default `10000`), `landMonthsHeld` (Int, default `12`),
    `landTaxExemptEntity` (String), `landLeasedOut` (Bool).
-/

namespace KzGlobal.Y2026.Req37Land579
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def has (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

/-- ст. 577: settlement, tiyn per m² on land other than the housing fund (column 3) and on the housing fund (column 4). -/
def settlementRates : List (String × Int × Int) :=
  [("Almaty", 2895, 96), ("Shymkent", 917, 58), ("Astana", 1930, 96), ("Aktau", 965, 58), ("Aktobe", 675, 58),
   ("Atyrau", 820, 58), ("Zhezkazgan", 820, 58), ("Kokshetau", 579, 58), ("Karaganda", 965, 58), ("Konaev", 917, 58),
   ("Kostanay", 627, 58), ("Kyzylorda", 868, 58), ("Uralsk", 579, 58), ("UstKamenogorsk", 965, 58), ("Pavlodar", 965, 58),
   ("Petropavlovsk", 579, 58), ("Semey", 868, 58), ("Taldykorgan", 917, 58), ("Taraz", 917, 58), ("Turkestan", 779, 39),
   ("AlmatyRegionCity", 675, 39), ("AlmatyRegionDistrictCity", 579, 39), ("AkmolaRegionCity", 579, 39),
   ("AkmolaRegionDistrictCity", 502, 39), ("Posyolok", 96, 13), ("Village", 48, 9)]

/-- ст. 578 п. 1: tiyn per hectare for bonitet points 0..100 and (index 101) "свыше 100". -/
def bonitetRates : List Int :=
  [
   4825, 9167, 13510, 17852, 22195, 26537, 30880, 35222, 39565, 43907, 48250, 53075,
   59241, 65408, 71568, 77735, 83901, 90067, 96229, 102396, 108466, 113870, 118907, 123935,
   128773, 134029, 139066, 144107, 149145, 154188, 159225, 164629, 169303, 174076, 178847, 183620,
   188387, 193158, 197931, 202702, 207475, 212686, 217819, 222861, 227898, 232941, 237979, 234022,
   248057, 253100, 258234, 263445, 269023, 274595, 280172, 285746, 291324, 296896, 302473, 308047,
   313625, 318836, 324775, 332549, 336461, 342305, 348925, 353995, 359839, 365681, 371525, 376929,
   382964, 389053, 395167, 401279, 407388, 413502, 419615, 425723, 431934, 437145, 443257, 449366,
   455480, 461592, 467701, 473815, 479927, 486036, 492150, 497554, 505448, 513432, 521422, 529409,
   537399, 545383, 553373, 561359, 569350, 579000
  ]

def bonitetRate (b : Int) : Int :=
  if b > 100 then 579000 else bonitetRates.getD (Int.toNat (max 0 b)) 0

/-- The ст. 577 rate in ten-thousandths of a tenge per m² (column 4 when `housing`). -/
def settlementRate (j : Lean.Json) (housing : Bool) : Option Int :=
  let s := TaxKernel.K.«settlement».str j
  match List.lookup s settlementRates with
  | some (c3, c4) => some (100 * (if housing then c4 else c3))
  | none =>
    if s == "otherRegionCity" || s == "otherDistrictCity" then
      (List.lookup (TaxKernel.K.«regionalCentre».str j) settlementRates).map fun (c3, _) =>
        if housing then 100 * (if s == "otherRegionCity" then 39 else 19)
        else c3 * (if s == "otherRegionCity" then 85 else 75)
    else none

def perHectareKinds : List String := ["aerodrome", "aerodromeOutside", "airportOutside", "industrialOutside"]
def airportInSettlementKinds : List String := ["airport", "airportTerminal"]
def housingKinds : List String := ["housing", "condoDwelling"]
def settlementKinds : List String := ["settlement", "industrialInSettlement", "condoNonResidential"]

def useKazakhText (comp j : Lean.Json) : Bool :=
  let pLang := TaxKernel.K.«statuteLanguage».str j
  let cLang :=
    let s1 := TaxKernel.K.«landStatuteLanguage».str comp
    if s1 != "" then s1 else TaxKernel.K.«statuteLanguage».str comp
  let lang := if pLang != "" then pLang else cLang
  if lang == "kk" || lang == "kz" || lang == "kaz" then true
  else if lang == "ru" || lang == "rus" then false
  else if TaxKernel.K.«useKazakhText».hasEntry j then TaxKernel.K.«useKazakhText».bool j
  else TaxKernel.K.«useKazakhText».bool comp

def isAirportInSettlement (j : Lean.Json) : Bool :=
  airportInSettlementKinds.contains (TaxKernel.K.«kind».str j) && !TaxKernel.K.«outsideSettlement».bool j

/-- ст. 582 п. 1 (±50 %) and ст. 579 п. 2 (reduction capped at 30 % for general industrial land inside settlements). -/
def landAdj (j : Lean.Json) : Int :=
  let k := TaxKernel.K.«kind».str j
  let raw := TaxKernel.K.«rateAdjustBp».int j 10000
  let floorBp := if k == "industrialInSettlement" then 7000 else 5000
  max floorBp (min 15000 raw)

/-- ст. 582 п. 2–4: coefficient 0 ("zero"), 0.1 ("tenth"), or 1.0; lost if lease-disqualified under п. 4. -/
def landCoefTenths (comp j : Lean.Json) : Int :=
  let disq :=
    if TaxKernel.K.«landCoefLeaseDisqualified».hasEntry j then TaxKernel.K.«landCoefLeaseDisqualified».bool j
    else TaxKernel.K.«landCoefLeaseDisqualified».bool comp
  if disq then 10
  else
    let c :=
      let p := TaxKernel.K.«landTaxCoefficient».str j
      if p != "" then p else TaxKernel.K.«landTaxCoefficient».str comp
    match c with
    | "zero" => 0
    | "tenth" => 1
    | _ => 10

/-- ст. 571 п. 3–4: non-taxpayer entity exemption. -/
def isExemptTaxpayer (comp j : Lean.Json) : Bool :=
  let e := TaxKernel.K.«landTaxExemptEntity».str comp
  let leased :=
    if TaxKernel.K.«landLeasedOut».hasEntry j then TaxKernel.K.«landLeasedOut».bool j
    else TaxKernel.K.«landLeasedOut».bool comp
  if ["stateInstitution", "publicSecondarySchool", "peasantFarm"].contains e then true
  else if ["correctionalEnterprise", "religiousAssociation"].contains e then !leased
  else false

def ownershipShareBp (j : Lean.Json) : Int :=
  max 0 (min 10000 (TaxKernel.K.«ownershipShareBp».int j 10000))

def monthsHeld (j : Lean.Json) : Int :=
  max 0 (min 12 (TaxKernel.K.«monthsHeld».int j 12))

/-- Synthesize convenience top-level plots from `company` fields when supplied. -/
def topLevelPlots (comp : Lean.Json) : List Lean.Json :=
  let settlement :=
    let s := TaxKernel.K.«landSettlement».str comp
    if s != "" then s else TaxKernel.K.«settlement».str comp
  let regCentre :=
    let s := TaxKernel.K.«landRegionalCentre».str comp
    if s != "" then s else TaxKernel.K.«regionalCentre».str comp
  let bonitet :=
    if TaxKernel.K.«landBonitet».hasEntry comp then TaxKernel.K.«landBonitet».int comp
    else TaxKernel.K.«bonitet».int comp
  let adj := TaxKernel.K.«landRateAdjustBp».int comp 10000
  let coef := TaxKernel.K.«landTaxCoefficient».str comp
  let outside := TaxKernel.K.«landOutsideSettlement».bool comp
  let share := TaxKernel.K.«landOwnershipShareBp».int comp 10000
  let months := TaxKernel.K.«landMonthsHeld».int comp 12
  let mkPlot (kind : String) (area : Int) : Lean.Json :=
    Lean.Json.mkObj
      [ ("kind", Lean.Json.str kind),
        ("areaM2", Lean.Json.num area),
        ("settlement", Lean.Json.str settlement),
        ("regionalCentre", Lean.Json.str regCentre),
        ("bonitet", Lean.Json.num bonitet),
        ("rateAdjustBp", Lean.Json.num adj),
        ("landTaxCoefficient", Lean.Json.str coef),
        ("outsideSettlement", Lean.Json.bool outside),
        ("ownershipShareBp", Lean.Json.num share),
        ("monthsHeld", Lean.Json.num months) ]
  let aeroArea := pos (TaxKernel.K.«aerodromeAreaM2».int comp)
  let termArea :=
    let a1 := pos (TaxKernel.K.«airportTerminalAreaM2».int comp)
    if a1 > 0 then a1 else pos (TaxKernel.K.«airportAreaM2».int comp)
  (if aeroArea > 0 then [mkPlot (if outside then "aerodromeOutside" else "aerodrome") aeroArea] else [])
  ++ (if termArea > 0 then [mkPlot (if outside then "airportOutside" else "airportTerminal") termArea] else [])

def landItems (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then []
  else
    let comp := cj g
    (TaxKernel.K.«landPlots».arr comp).toList ++ topLevelPlots comp

/-- Compute land tax (tenge) for one plot, or `none` when its kind or settlement is unrecognised. -/
def landTax (comp j : Lean.Json) : Option Int :=
  let k := TaxKernel.K.«kind».str j
  let a := pos (TaxKernel.K.«areaM2».int j)
  let adj := landAdj j
  let c := landCoefTenths comp j
  let share := ownershipShareBp j
  let months := monthsHeld j
  let kk := useKazakhText comp j
  let outside := TaxKernel.K.«outsideSettlement».bool j
  let scalePerHa (rateTiynHa : Int) : Int :=
    if isExemptTaxpayer comp j then 0
    else if share == 10000 && months == 12 then
      divR .halfUp (rateTiynHa * a * adj * c) (100 * 10000 * 10000 * 10)
    else
      divR .halfUp (rateTiynHa * a * adj * c * share * months) (100 * 10000 * 10000 * 10 * 10000 * 12)
  let scalePerM2 (rateTenThousandths : Int) : Int :=
    if isExemptTaxpayer comp j then 0
    else if share == 10000 && months == 12 then
      divR .halfUp (rateTenThousandths * a * adj * c) (10000 * 10000 * 10)
    else
      divR .halfUp (rateTenThousandths * a * adj * c * share * months) (10000 * 10000 * 10 * 10000 * 12)
  if perHectareKinds.contains k then
    some (scalePerHa (bonitetRate (TaxKernel.K.«bonitet».int j)))
  else if airportInSettlementKinds.contains k then
    if outside then
      some (scalePerHa (bonitetRate (TaxKernel.K.«bonitet».int j)))
    else if kk then
      some (scalePerHa (bonitetRate (TaxKernel.K.«bonitet».int j)))
    else
      (settlementRate j false).map scalePerM2
  else if housingKinds.contains k || settlementKinds.contains k then
    (settlementRate j (housingKinds.contains k)).map scalePerM2
  else none

def landStatute (comp j : Lean.Json) : String :=
  let k := TaxKernel.K.«kind».str j
  let outside := TaxKernel.K.«outsideSettlement».bool j
  let kk := useKazakhText comp j
  let base :=
    if k == "aerodrome" && !outside then
      "Налоговый кодекс 2025 ст. 579 п. 3 ч. 1 (аэродромы в черте населенного пункта: ставки ст. 578 за гектар по баллу бонитета), ст. 582"
    else if k == "aerodromeOutside" || (k == "aerodrome" && outside) then
      "Налоговый кодекс 2025 ст. 578 п. 1 (аэродромы вне населенного пункта: ставки за гектар по баллу бонитета), ст. 582"
    else if k == "airportOutside" || (airportInSettlementKinds.contains k && outside) then
      "Налоговый кодекс 2025 ст. 578 п. 1 (аэропорты вне населенного пункта: ставки за гектар по баллу бонитета), ст. 582"
    else if airportInSettlementKinds.contains k then
      if kk then
        "Налоговый кодекс 2025 ст. 579 п. 3 ч. 2 (әуежайлар, әуеайлақтарды қоспағанда: қазақша мәтін бойынша 578-бап мөлшерлемелері за гектар), ст. 582"
      else
        "Налоговый кодекс 2025 ст. 579 п. 3 ч. 2 (аэропорты, кроме аэродромов: ставки ст. 577 за м², русский текст), ст. 582"
    else if k == "industrialOutside" then
      "Налоговый кодекс 2025 ст. 578 п. 1 (за гектар по баллу бонитета), ст. 582"
    else if k == "industrialInSettlement" then
      "Налоговый кодекс 2025 ст. 577 (графа 3), ст. 579 п. 1–2 (снижение не более 30 %), ст. 582"
    else if k == "condoNonResidential" then
      "Налоговый кодекс 2025 ст. 583 п. 9 подп. 2) (нежилое помещение: графа 3 таблицы ст. 577, русский текст), ст. 582"
    else if k == "condoDwelling" then
      "Налоговый кодекс 2025 ст. 583 п. 9 подп. 1) (жилище: графа 4 таблицы ст. 577), ст. 582"
    else if k == "housing" then
      "Налоговый кодекс 2025 ст. 577 (графа 4, жилищный фонд), ст. 582"
    else
      "Налоговый кодекс 2025 ст. 577 (графа 3), ст. 579 п. 1, ст. 582"
  if isExemptTaxpayer comp j then
    s!"{base}; ст. 571 п. 3 (non-taxpayer category {TaxKernel.K.«landTaxExemptEntity».str comp})"
  else base

def landCharges (g : CanonGlobal) : List Charge :=
  let comp := cj g
  (landItems g).zipIdx.filterMap fun (j, i) =>
    (landTax comp j).map fun t =>
      flatCharge .propertyRecurrent "Земельный налог (юридические лица)" t
        (event := s!"land plot {i + 1} ({TaxKernel.K.«kind».str j})")
        (level := .local) (base := pos (TaxKernel.K.«areaM2».int j))
        (statute := landStatute comp j)

def family : Family :=
  { name := "4100 земельный налог юридических лиц (2026)", id := some KzGlobal.FamilyIds.fam41002026, covers := [],
    run := fun _ g _ => landCharges g }

def unsupported (g : CanonGlobal) : List String :=
  let comp := cj g
  let items := landItems g
  let unknownNotes :=
    (items.filter (fun j => (landTax comp j).isNone)).map fun j =>
      s!"4100 земельный налог: plot kind {TaxKernel.K.«kind».str j} / settlement {TaxKernel.K.«settlement».str j} not read (agricultural land, ст. 576, and other categories are not modelled)"
  let bilingualNotes :=
    (items.filter (fun j => isAirportInSettlement j && (landTax comp j).isSome)).map fun j =>
      if useKazakhText comp j then
        "4100 земельный налог: ст. 579 п. 3 ч. 2 applied under the Kazakh official text (art. 578 per-hectare bonitet rates for airports excluding aerodromes inside settlements); the Russian official text cites art. 577 (per-m² settlement rates)"
      else
        "4100 земельный налог: ст. 579 п. 3 ч. 2 applied under the Russian official text (art. 577 per-m² settlement rates for airports excluding aerodromes inside settlements); the Kazakh official text cites art. 578 (per-hectare bonitet rates)"
  unknownNotes ++ bilingualNotes

/-! ## Hand-checked statute guards -/

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bonitetRates.length == 102
#guard bonitetRate 47 == 234022
#guard bonitetRate 50 == 258234
#guard bonitetRate 101 == 579000

-- 1 000 m² general settlement land in Almaty: 28.95 * 1 000 = 28 950 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "settlement"), ("settlement", "Almaty"), ("areaM2", 1000)]) == some 28950

-- 10 ha (100 000 m²) aerodrome inside settlement at bonitet 50 (art. 579(3) para 1 -> art. 578): 2 582.34 * 10 = 25 823 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "aerodrome"), ("bonitet", 50), ("areaM2", 100000)]) == some 25823

-- 50 ha (500 000 m²) airport terminal in Almaty, bonitet 50 (art. 579(3) para 2):
-- Russian official text (art. 577): 28.95 * 500 000 = 14 475 000 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "airportTerminal"), ("settlement", "Almaty"), ("bonitet", 50), ("areaM2", 500000)]) == some 14475000
-- Kazakh official text (art. 578): 2 582.34 * 50 = 129 117 KZT (delta = 14 345 883 KZT)
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "airportTerminal"), ("settlement", "Almaty"), ("bonitet", 50), ("areaM2", 500000), ("statuteLanguage", "kk")]) == some 129117

-- Art. 579(2) vs art. 579(3): 50 % maslikhat reduction (rateAdjustBp = 5000)
-- On general industrialInSettlement: capped at 30 % reduction (7000 bp) -> 28.95 * 1 000 * 0.7 = 20 265 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "industrialInSettlement"), ("settlement", "Almaty"), ("areaM2", 1000), ("rateAdjustBp", 5000)]) == some 20265
-- On airportTerminal (art. 579(3) excluded from art. 579(2)): full 50 % reduction (5000 bp) -> 28.95 * 1 000 * 0.5 = 14 475 KZT
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "airportTerminal"), ("settlement", "Almaty"), ("areaM2", 1000), ("rateAdjustBp", 5000)]) == some 14475
-- On aerodrome (art. 579(3) excluded from art. 579(2)): full 50 % reduction (5000 bp) -> 2 582.34 * 10 * 0.5 = 12 912 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "aerodrome"), ("bonitet", 50), ("areaM2", 100000), ("rateAdjustBp", 5000)]) == some 12912

-- Regional city (Kostanay, 85 % of 6.27 = 5.3295): 1 000 m² = 5 330 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "settlement"), ("settlement", "otherRegionCity"), ("regionalCentre", "Kostanay"), ("areaM2", 1000)]) == some 5330

-- Partial year (6 months) and co-ownership (50 % = 5000 bp): 14 475 000 * 0.5 * 0.5 = 3 618 750 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "airportTerminal"), ("settlement", "Almaty"), ("areaM2", 500000), ("ownershipShareBp", 5000), ("monthsHeld", 6)]) == some 3618750

-- Art. 582(2)-(4) coefficient 0.1 and lease disqualification
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "airportTerminal"), ("settlement", "Almaty"), ("areaM2", 500000), ("landTaxCoefficient", "tenth")]) == some 1447500
#guard landTax (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("kind", "airportTerminal"), ("settlement", "Almaty"), ("areaM2", 500000), ("landTaxCoefficient", "tenth"), ("landCoefLeaseDisqualified", true)]) == some 14475000

-- Art. 571(3)-(4) non-taxpayer and lease override
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [("landTaxExemptEntity", "religiousAssociation")])
  (Lean.Json.mkObj [("kind", "settlement"), ("settlement", "Almaty"), ("areaM2", 1000)]) == some 0
#guard landTax (Lean.Json.mkObj [("landTaxExemptEntity", "religiousAssociation"), ("landLeasedOut", true)])
  (Lean.Json.mkObj [("kind", "settlement"), ("settlement", "Almaty"), ("areaM2", 1000)]) == some 28950

end KzGlobal.Y2026.Req37Land579

-- B6 statute tests: begin (tenge, 2026; ст. 577 rates read in the saved adilet text law/kz_taxcode_adilet_20261211.txt; expected values by arithmetic from the anchored table (KzGlobal/Anchors.lean); not the model's output)
/- Налоговый кодекс 2025 ст. 577 (per m²): Астана 19,30 (other land) / 0,96 (housing fund); Караганда 9,65; Села 0,48 / 0,09;
   rows 27-28: other cities of oblast significance 85 %, of district significance 75 % of the oblast centre's rate (column 3),
   0,39 / 0,19 on housing. Rates in ten-thousandths of a tenge: 193 000, 9 600, 72 375 (75 % x 9,65), 1 900.
   1 000 m² of settlement land in Astana: 19 300; 1 000 m² of housing in Astana: 960; 10 000 m² of housing in a village: 900;
   1 000 m² in a district city of the Karaganda oblast: 7 237,5 -> 7 238; 1 000 m² of other land in a village: 480. -/
-- provenance: statute (Налоговый кодекс 2025 ст. 577 rows 3, 9, 27-28, 30, via anchor anchor_KzGlobal_Y2026_Req37Land579_settlementRates)
#guard KzGlobal.Y2026.Req37Land579.settlementRate (Lean.Json.mkObj [("settlement", "Astana")]) false == some 193000
#guard KzGlobal.Y2026.Req37Land579.settlementRate (Lean.Json.mkObj [("settlement", "Astana")]) true == some 9600
#guard KzGlobal.Y2026.Req37Land579.settlementRate (Lean.Json.mkObj [("settlement", "otherDistrictCity"), ("regionalCentre", "Karaganda")]) false == some 72375
#guard KzGlobal.Y2026.Req37Land579.settlementRate (Lean.Json.mkObj [("settlement", "otherDistrictCity"), ("regionalCentre", "Karaganda")]) true == some 1900
#guard KzGlobal.Y2026.Req37Land579.landTax (Lean.Json.mkObj []) (Lean.Json.mkObj [("kind", "settlement"), ("settlement", "Astana"), ("areaM2", 1000)]) == some 19300
#guard KzGlobal.Y2026.Req37Land579.landTax (Lean.Json.mkObj []) (Lean.Json.mkObj [("kind", "housing"), ("settlement", "Astana"), ("areaM2", 1000)]) == some 960
#guard KzGlobal.Y2026.Req37Land579.landTax (Lean.Json.mkObj []) (Lean.Json.mkObj [("kind", "housing"), ("settlement", "Village"), ("areaM2", 10000)]) == some 900
#guard KzGlobal.Y2026.Req37Land579.landTax (Lean.Json.mkObj []) (Lean.Json.mkObj [("kind", "settlement"), ("settlement", "otherDistrictCity"), ("regionalCentre", "Karaganda"), ("areaM2", 1000)]) == some 7238
#guard KzGlobal.Y2026.Req37Land579.landTax (Lean.Json.mkObj []) (Lean.Json.mkObj [("kind", "settlement"), ("settlement", "Village"), ("areaM2", 1000)]) == some 480
-- B6 statute tests: end
