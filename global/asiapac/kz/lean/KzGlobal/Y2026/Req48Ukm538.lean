import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Kazakhstan 2026: Excise exclusion on re-marking alcoholic products with UKM control marks (art. 538(3)(3), art. 175(2)-(3), art. 537(6)(1), art. 543)

Worker: 4 Neon (job mfx48). Tax year 2026 only.

## Official sources (in force 1 January 2026)
* **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII** (in force 2026-01-01):
  - Russian official text: `https://old.adilet.zan.kz/rus/docs/K2500000214` (database as of 2026-11-17),
    held copy `global/y2026/workB/fetch/kz/tc2025.html.txt`
    (SHA-256 `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`);
    re-verified live on `https://old.adilet.zan.kz/rus/docs/K2500000214`
    (SHA-256 `ce907213ae9ba8cbf799b4aea7158f7af3dd43c09cd0e65376d7f6fd76707d3d`).
  - Kazakh official text: `https://old.adilet.zan.kz/kaz/docs/K2500000214`
    (SHA-256 `1b08caebfacf9774707635b268f5d4322c8d1ef1a8b9b55b31a34608c17454bf`).
* **Historical numbering reference (superseded 2017 Tax Code No. 120-VI)**:
  held copy `exchange/law/KZ/tc_wb20250611.txt` — former art. 464(3)(3) cited `пункте 2 статьи 172`
  (where art. 172(2) listed excisable goods subject to mandatory marking and art. 172(3) listed persons performing marking).
  In the 2025 Tax Code No. 214-VIII (effective 2026-01-01), former art. 464 became **art. 538** (art. 464 in the 2025 Code
  is VAT turnover adjustment), and former art. 172 became **art. 175**, with paragraphs 2 and 3 transposed.

## Statutory provisions and verbatim text (tax year 2026)
* **Art. 538(3)(3)** (Excise exemption on re-marking with new-sample UKM):
  - RU: `"3. Освобождаются от обложения акцизом: 3) подакцизные товары, указанные в пункте 2 статьи 175 настоящего Кодекса, подлежащие перемаркировке учетно-контрольными марками нового образца, если по указанным товарам акциз был ранее уплачен;"`
  - KZ: `"3. Мыналар акциз салудан босатылады: 3) егер аталған тауарлар бойынша акциз бұрын төленсе, жаңа үлгідегі есепке алу-бақылау маркаларымен қайта таңбалауға жататын, осы Кодекстің 175-бабының 2-тармағында көрсетілген акцизделетін тауарлар;"`
* **Art. 175(2)** (Persons performing marking — lists persons only, no goods):
  - RU: `"2. Маркировку осуществляют: 1) производители и импортеры подакцизных товаров; 2) банкротные и реабилитационные управляющие при реализации имущества (активов) должника."`
  - KZ: `"2. Таңбалауды: 1) акцизделетін тауарларды өндірушілер мен импорттаушылар; 2) борышкердің мүлкін (активтерін) өткізу кезінде банкроттықты және оңалтуды басқарушылар жүзеге асырады."`
* **Art. 175(3)** (Goods subject to mandatory marking):
  - RU: `"3. Если иное не установлено настоящей статьей, обязательной маркировке подлежат: 1) алкогольная продукция, за исключением вина наливом (виноматериала), пива и пивного напитка, – учетно-контрольными марками; 2) табачные изделия – средствами идентификации."`
  - KZ: `"3. Егер осы бапта өзгеше белгіленбесе, мыналар: 1) толысылған шарапты (шарап материалын), сыра мен сыра сусынын қоспағанда, алкоголь өнімі – есепке алу-бақылау маркаларымен; 2) темекі бұйымдары сәйкестендіру құралдарымен міндетті таңбалауға жатады."`
* **Cross-reference mismatch (both official texts, RU and KZ)**:
  Art. 538(3)(3) refers to `"пункте 2 статьи 175"` / `"175-бабының 2-тармағында"`, which lists only the persons
  who perform marking, whereas excisable goods subject to UKM marking are listed in **art. 175(3)(1)**.
  This module supports both readings via `strictCitation` (default `false`):
  - `strictCitation = false` (substantive reading): art. 538(3)(3) applies to UKM-marked alcoholic products in art. 175(3)(1);
    repeat excise on re-marking with new-sample UKM is `0 KZT` when prior excise was paid.
  - `strictCitation = true` (literal reading): art. 175(2) lists no excisable goods, so the art. 538(3)(3) exemption
    does not match any good and repeat excise is computed at the full art. 537(6)(1) rate.
* **Art. 537(6)(1) 2026 excise rates for UKM-marked alcohol**:
  - Row 8 (`из 2205, 2206, 2208`): `"Алкогольная продукция (кроме вин, вина наливом (виноматериала), пива и пивного напитка)"`
    — **2 805 тенге / литр 100 % спирта**.
  - Row 9 (`из 2204`): `"Вино"` — **38 тенге / литр**.
* **Art. 538(2) & art. 543(1)–(2)** (Spoilage or loss of UKM):
  - Art. 538(2) RU: `"2. Порча, утрата средств идентификации, учетно-контрольных марок рассматриваются как реализация подакцизных товаров."`
  - Art. 543(1) RU: excise calculated at statutory rates on container volume (`объему емкости (тары)`) indicated on the UKM.
  - Art. 543(2) RU: relief (`0 KZT`) applies in cases of `(1)` emergency / state of emergency (`чрезвычайных ситуаций и (или) в период действия чрезвычайного положения`) for spoiled or lost UKM, or `(2)` spoiled UKM accepted by the tax authority on an act of write-off and destruction (`акта о списании и уничтожении`).
* **Art. 549(4)**: Producers of UKM-marked alcohol pay excise before obtaining UKM or on shipment day with obligation under art. 175.

## Provision conditions
| Condition | Citation | Status |
|---|---|---|
| Tax year 2026 | Tax Code No. 214-VIII (in force 2026-01-01) | Modelled (`Y2026.plan`) |
| Good subject to mandatory UKM marking (alcohol excl. bulk wine, beer, beer drinks; excl. tobacco) | art. 175(3)(1)-(2) | Modelled (`spirits`, `wine` eligible; `wineBulk`, `beer`, `tobacco` excluded with note) |
| Re-marking with new-sample UKM (`учетно-контрольными марками нового образца`) | art. 538(3)(3) | Input flag (`isNewSampleUkm`, default `true` for `remarking`) |
| Prior excise paid on those goods (`если по указанным товарам акциз был ранее уплачен`) | art. 538(3)(3) | Input flag (`priorExcisePaid`, default `false` so rule is never wider than law) |
| Cross-reference reading (`п. 2 ст. 175` vs `п. 3 ст. 175`) | art. 538(3)(3), art. 175(2)-(3) | Input flag (`strictCitation`, default `false`) |
| Spoilage / loss of UKM (`operation = "spoiledUkm" | "lostUkm"`) and art. 543(2) relief | art. 538(2), art. 543(1)-(2) | Modelled with input flags (`dueToEmergency`, `hasDestructionAct`) |
| Taxpayer role (producer, importer, bankruptcy/rehabilitation manager) | art. 175(2) | Input-driven (company or top-level UKM input) |
| Imported alcohol > 500,000 KZT customs value (10% ad valorem) | art. 537(6)(1) row 22 | Not modelled |
| Art. 175(6) marking exemptions (export, duty-free, transit, personal import <= 3 L) | art. 175(6) | Not modelled |

## Inputs (all optional; read under `company` when `entity == company`, else top-level)
* `ukmRemarking` (Array of objects): list of UKM re-marking / spoilage / loss operations. Each element:
  - `good` (String): `"spirits"` / `"alcohol"` / `"vodka"` / `"cognac"` / `"whisky"` / `"liquor"` / `"brandy"` / `"gin"` / `"rum"` (art. 537(6)(1) row 8: 2,805 KZT/L 100% alcohol);
    `"wine"` / `"bottledWine"` / `"wineBottled"` (art. 537(6)(1) row 9: 38 KZT/L);
    non-UKM goods (`"wineBulk"`, `"wineMaterial"`, `"beer"`, `"beerDrink"`, `"tobacco"`, `"cigarettes"`, `"tobaccoOther"`) emit an `unsupported` note and no UKM exclusion.
  - Volume: `quantityMl` (Int, millilitres), or `litres` / `volumeLitres` (Int, litres), or `quantity` (Int, millilitres).
    For spirits, alcohol content via `pureAlcoholMl` (Int, ml of 100% alcohol), or `pureAlcoholLitres` (Int, L of 100% alcohol),
    or `abvBp` (Int, alcohol by volume in basis points, e.g. `4000` = 40.00%, default `4000`).
  - `operation` (String, default `"remarking"`): `"remarking"`, `"spoiledUkm"`, or `"lostUkm"`.
  - `isNewSampleUkm` (Bool, default `true`): whether re-marking uses new-sample UKM.
  - `priorExcisePaid` (Bool, default `false`): whether excise on the goods was previously paid.
  - `dueToEmergency` (Bool, default `false`): art. 543(2)(1) emergency / state of emergency relief.
  - `hasDestructionAct` (Bool, default `false`): art. 543(2)(2) tax authority write-off & destruction act (spoiled UKM only).
  - `strictCitation` (Bool, optional): overrides parent-level `strictCitation` flag.
* Flat single-item convenience fields (used only if `ukmRemarking` is absent/empty):
  - `ukmRemarkingGood` (or `ukmAlcoholGood`) (String): if non-empty, builds one item.
  - `ukmQuantityMl`, `ukmLitres`, `ukmPureAlcoholMl`, `ukmPureAlcoholLitres`, `ukmAbvBp`,
    `ukmOperation`, `ukmIsNewSample` / `isNewSampleUkm`, `ukmPriorExcisePaid` / `priorExcisePaid`,
    `ukmDueToEmergency`, `ukmHasDestructionAct`, `strictCitation`.

Family is silent when no UKM re-marking inputs are provided.
-/

namespace KzGlobal.Y2026.Req48Ukm538
open TaxKernel TaxKernel.Global

/-- Tax Code 2025 art. 537(6)(1) row 8: 2,805 KZT per litre of 100% alcohol. -/
def rateSpirits26 : Int := 2805

/-- Tax Code 2025 art. 537(6)(1) row 9: 38 KZT per litre of wine. -/
def rateWine26 : Int := 38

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

/-- Good classification under Tax Code 2025 art. 175(3)(1)-(2) and art. 537(6)(1). -/
inductive UkmGood where
  | spirits       -- art. 175(3)(1) UKM-marked; art. 537(6)(1) row 8 (2,805 KZT/L 100% alcohol)
  | wine          -- art. 175(3)(1) UKM-marked; art. 537(6)(1) row 9 (38 KZT/L)
  | nonUkmBulkWine -- art. 175(3)(1) excluded from UKM ("за исключением вина наливом (виноматериала)")
  | nonUkmBeer     -- art. 175(3)(1) excluded from UKM ("пива и пивного напитка")
  | nonUkmTobacco  -- art. 175(3)(2) uses identification means ("средствами идентификации"), not UKM
  | unknown
  deriving BEq, DecidableEq, Repr

/-- UKM event type under art. 538(3)(3) and art. 538(2) / art. 543. -/
inductive UkmOp where
  | remarking
  | spoiledUkm
  | lostUkm
  deriving BEq, DecidableEq, Repr

def parseUkmGood (raw : String) : UkmGood :=
  let s := raw.toLower
  if ["spirits", "alcohol", "vodka", "cognac", "whisky", "whiskey", "brandy", "gin", "rum", "liquor", "liqueur", "alcoholother"].contains s then
    .spirits
  else if ["wine", "bottledwine", "winebottled", "wine_bottled", "sparklingwine", "champagne"].contains s then
    .wine
  else if ["winebulk", "wine_bulk", "winematerial", "wine_material", "bulkwine", "bulk_wine"].contains s then
    .nonUkmBulkWine
  else if ["beer", "beerdrink", "beer_drink"].contains s then
    .nonUkmBeer
  else if ["tobacco", "cigarettes", "tobaccoother", "tobacco_other", "cigars"].contains s then
    .nonUkmTobacco
  else
    .unknown

def parseUkmOp (raw : String) : UkmOp :=
  let s := raw.toLower
  if s == "spoiledukm" || s == "spoiled_ukm" || s == "spoiled" then .spoiledUkm
  else if s == "lostukm" || s == "lost_ukm" || s == "lost" then .lostUkm
  else .remarking

structure UkmItem where
  goodRaw : String
  good : UkmGood
  op : UkmOp
  volMl : Int             -- container volume in ml
  abvBp : Int             -- alcohol by volume in basis points (spirits only; default 4000 = 40.00%)
  pureAlcMlOpt : Option Int -- explicit ml of 100% alcohol when provided directly
  isNewSampleUkm : Bool
  priorExcisePaid : Bool
  dueToEmergency : Bool
  hasDestructionAct : Bool
  strictCitation : Bool

def defaultStrictCitation (g : CanonGlobal) : Bool :=
  let s := scopeJson g
  TaxKernel.K.«strictCitation».bool s || TaxKernel.K.«strictCitation».bool g.raw

def defaultPriorExcisePaid (g : CanonGlobal) : Bool :=
  let s := scopeJson g
  TaxKernel.K.«ukmPriorExcisePaid».bool s || TaxKernel.K.«priorExcisePaid».bool s
    || TaxKernel.K.«ukmPriorExcisePaid».bool g.raw || TaxKernel.K.«priorExcisePaid».bool g.raw

def parseVolMl (j : Lean.Json) : Int :=
  if TaxKernel.K.«quantityMl».hasEntry j then pos (TaxKernel.K.«quantityMl».int j)
  else if TaxKernel.K.«ukmQuantityMl».hasEntry j then pos (TaxKernel.K.«ukmQuantityMl».int j)
  else if TaxKernel.K.«litres».hasEntry j then pos (TaxKernel.K.«litres».int j) * 1000
  else if TaxKernel.K.«volumeLitres».hasEntry j then pos (TaxKernel.K.«volumeLitres».int j) * 1000
  else if TaxKernel.K.«ukmLitres».hasEntry j then pos (TaxKernel.K.«ukmLitres».int j) * 1000
  else if TaxKernel.K.«quantity».hasEntry j then pos (TaxKernel.K.«quantity».int j)
  else 0

def parsePureAlcMlOpt (j : Lean.Json) : Option Int :=
  if TaxKernel.K.«pureAlcoholMl».hasEntry j then some (pos (TaxKernel.K.«pureAlcoholMl».int j))
  else if TaxKernel.K.«ukmPureAlcoholMl».hasEntry j then some (pos (TaxKernel.K.«ukmPureAlcoholMl».int j))
  else if TaxKernel.K.«pureAlcoholLitres».hasEntry j then some (pos (TaxKernel.K.«pureAlcoholLitres».int j) * 1000)
  else if TaxKernel.K.«ukmPureAlcoholLitres».hasEntry j then some (pos (TaxKernel.K.«ukmPureAlcoholLitres».int j) * 1000)
  else none

def parseAbvBp (j : Lean.Json) : Int :=
  if TaxKernel.K.«abvBp».hasEntry j then pos (TaxKernel.K.«abvBp».int j)
  else if TaxKernel.K.«ukmAbvBp».hasEntry j then pos (TaxKernel.K.«ukmAbvBp».int j)
  else 4000

def parseUkmObj (g : CanonGlobal) (j : Lean.Json) : UkmItem :=
  let goodRaw :=
    let a := TaxKernel.K.«good».str j
    if a != "" then a
    else let b := TaxKernel.K.«ukmRemarkingGood».str j
    if b != "" then b
    else TaxKernel.K.«ukmAlcoholGood».str j
  let opRaw :=
    let a := TaxKernel.K.«operation».str j
    if a != "" then a else TaxKernel.K.«ukmOperation».str j
  let isNew :=
    if TaxKernel.K.«isNewSampleUkm».hasEntry j then TaxKernel.K.«isNewSampleUkm».bool j
    else if TaxKernel.K.«ukmIsNewSample».hasEntry j then TaxKernel.K.«ukmIsNewSample».bool j
    else true
  let priorPaid :=
    if TaxKernel.K.«priorExcisePaid».hasEntry j then TaxKernel.K.«priorExcisePaid».bool j
    else if TaxKernel.K.«ukmPriorExcisePaid».hasEntry j then TaxKernel.K.«ukmPriorExcisePaid».bool j
    else defaultPriorExcisePaid g
  let emerg :=
    if TaxKernel.K.«dueToEmergency».hasEntry j then TaxKernel.K.«dueToEmergency».bool j
    else TaxKernel.K.«ukmDueToEmergency».bool j
  let destr :=
    if TaxKernel.K.«hasDestructionAct».hasEntry j then TaxKernel.K.«hasDestructionAct».bool j
    else TaxKernel.K.«ukmHasDestructionAct».bool j
  let strict :=
    if TaxKernel.K.«strictCitation».hasEntry j then TaxKernel.K.«strictCitation».bool j
    else defaultStrictCitation g
  { goodRaw := goodRaw,
    good := parseUkmGood goodRaw,
    op := parseUkmOp opRaw,
    volMl := parseVolMl j,
    abvBp := parseAbvBp j,
    pureAlcMlOpt := parsePureAlcMlOpt j,
    isNewSampleUkm := isNew,
    priorExcisePaid := priorPaid,
    dueToEmergency := emerg,
    hasDestructionAct := destr,
    strictCitation := strict }

def ukmItems (g : CanonGlobal) : List UkmItem :=
  let s := scopeJson g
  let arr :=
    let a := (TaxKernel.K.«ukmRemarking».arr s).toList
    if !a.isEmpty then a else (TaxKernel.K.«ukmRemarking».arr g.raw).toList
  if !arr.isEmpty then
    arr.map (parseUkmObj g)
  else
    let flatGood :=
      let a := TaxKernel.K.«ukmRemarkingGood».str s
      if a != "" then a
      else let b := TaxKernel.K.«ukmAlcoholGood».str s
      if b != "" then b
      else let c := TaxKernel.K.«ukmRemarkingGood».str g.raw
      if c != "" then c
      else TaxKernel.K.«ukmAlcoholGood».str g.raw
    if flatGood == "" then []
    else
      let src := if TaxKernel.K.«ukmRemarkingGood».hasEntry s || TaxKernel.K.«ukmAlcoholGood».hasEntry s then s else g.raw
      [parseUkmObj g src]

/-- Pure alcohol volume in ml (for spirits) or container volume in ml (for wine). -/
def taxBaseMl (it : UkmItem) : Int :=
  match it.good with
  | .spirits =>
    match it.pureAlcMlOpt with
    | some p => pos p
    | none => divR .halfUp (pos it.volMl * pos it.abvBp) 10000
  | .wine => pos it.volMl
  | _ => 0

/-- Full statutory excise (KZT) under Tax Code 2025 art. 537(6)(1) rows 8-9 before exemption. -/
def baseExcise26 (it : UkmItem) : Int :=
  match it.good with
  | .spirits =>
    match it.pureAlcMlOpt with
    | some p => divR .halfUp (pos p * rateSpirits26) 1000
    | none => divR .halfUp (pos it.volMl * pos it.abvBp * rateSpirits26) 10000000
  | .wine =>
    divR .halfUp (pos it.volMl * rateWine26) 1000
  | _ => 0

/-- Whether an item qualifies substantively for the art. 538(3)(3) re-marking excise exclusion. -/
def remarkingExcludedSubstantive (it : UkmItem) : Bool :=
  (it.good == .spirits || it.good == .wine)
    && it.op == .remarking
    && it.isNewSampleUkm
    && it.priorExcisePaid

/-- Whether a spoiled/lost UKM item qualifies for art. 543(2) relief. -/
def spoilageRelieved (it : UkmItem) : Bool :=
  match it.op with
  | .spoiledUkm => it.dueToEmergency || it.hasDestructionAct
  | .lostUkm => it.dueToEmergency
  | .remarking => false

/-- Effective excise due (KZT) on a UKM-marked alcoholic good. -/
def ukmExciseDue (it : UkmItem) : Int :=
  match it.good with
  | .spirits | .wine =>
    match it.op with
    | .remarking =>
      if remarkingExcludedSubstantive it && !it.strictCitation then 0
      else baseExcise26 it
    | .spoiledUkm | .lostUkm =>
      if spoilageRelieved it then 0 else baseExcise26 it
  | _ => 0

def goodLabel : UkmGood → String
  | .spirits => "алкогольная продукция (спиртные напитки, ст. 537 п. 6 подп. 1) стр. 8)"
  | .wine => "вино (ст. 537 п. 6 подп. 1) стр. 9)"
  | _ => ""

def rateLabel : UkmGood → String
  | .spirits => "2 805 тенге/л 100 % спирта"
  | .wine => "38 тенге/л"
  | _ => ""

def opLabel : UkmOp → String
  | .remarking => "UKM re-marking"
  | .spoiledUkm => "spoiled UKM"
  | .lostUkm => "lost UKM"

def chargeName : String := "Акциз при перемаркировке / утрате УКМ (алкогольная продукция)"

def ukmCharges (g : CanonGlobal) : List Charge :=
  (ukmItems g).filterMap fun it =>
    match it.good with
    | .spirits | .wine =>
      let b := taxBaseMl it
      if b <= 0 then none else
      let full := baseExcise26 it
      let due := ukmExciseDue it
      let stat :=
        match it.op with
        | .remarking =>
          if remarkingExcludedSubstantive it && !it.strictCitation then
            s!"Налоговый кодекс 2025 ст. 538 п. 3 подп. 3) (освобождение от повторного акциза при перемаркировке УКМ нового образца при ранее уплаченном акцизе; текст ст. 538 п. 3 подп. 3) ссылается на п. 2 ст. 175 вместо п. 3 ст. 175 подп. 1); применено содержательно к {goodLabel it.good}; базовый акциз {full} тенге не взимается)"
          else if remarkingExcludedSubstantive it && it.strictCitation then
            s!"Налоговый кодекс 2025 ст. 537 п. 6 подп. 1) ({rateLabel it.good}), ст. 549 п. 4; буквальное прочтение ст. 538 п. 3 подп. 3) (ссылка на п. 2 ст. 175 указывает лишь субъектов маркировки, а не товары из п. 3 ст. 175 подп. 1), вследствие чего освобождение не применяется)"
          else if !it.priorExcisePaid then
            s!"Налоговый кодекс 2025 ст. 537 п. 6 подп. 1) ({rateLabel it.good}), ст. 538 п. 3 подп. 3), ст. 549 п. 4 (освобождение при перемаркировке УКМ не применяется: условие предварительной уплаты акциза не выполнено)"
          else
            s!"Налоговый кодекс 2025 ст. 537 п. 6 подп. 1) ({rateLabel it.good}), ст. 538 п. 3 подп. 3), ст. 549 п. 4 (освобождение применяется только при перемаркировке УКМ нового образца)"
        | .spoiledUkm =>
          if spoilageRelieved it then
            s!"Налоговый кодекс 2025 ст. 538 п. 2, ст. 543 п. 2 (порча УКМ освобождена от акциза при ЧС/ЧП или при наличии акта о списании и уничтожении; базовый акциз {full} тенге)"
          else
            s!"Налоговый кодекс 2025 ст. 538 п. 2, ст. 543 п. 1, ст. 537 п. 6 подп. 1) ({rateLabel it.good}; порча УКМ рассматривается как реализация подакцизных товаров)"
        | .lostUkm =>
          if spoilageRelieved it then
            s!"Налоговый кодекс 2025 ст. 538 п. 2, ст. 543 п. 2 подп. 1) (утрата УКМ вследствие ЧС/ЧП; базовый акциз {full} тенге)"
          else
            s!"Налоговый кодекс 2025 ст. 538 п. 2, ст. 543 п. 1, ст. 537 п. 6 подп. 1) ({rateLabel it.good}; утрата УКМ рассматривается как реализация подакцизных товаров; акт списания по ст. 543 п. 2 подп. 2) применим только к испорченным маркам)"
      let ev :=
        match it.good with
        | .spirits => s!"{opLabel it.op}: spirits ({b} ml pure alc)"
        | .wine => s!"{opLabel it.op}: wine ({b} ml)"
        | _ => ""
      some (charge .excise chargeName b id (fun _ => due)
        (bearer := .entity)
        (event := ev)
        (statute := stat))
    | _ => none

def family : Family :=
  { name := "5121 акциз при перемаркировке УКМ (ст. 538 п. 3 подп. 3), 2026)",
    covers := [],
    run := fun _ g _ => ukmCharges g }

def unsupported (g : CanonGlobal) : List String :=
  (ukmItems g).filterMap fun it =>
    match it.good with
    | .nonUkmBulkWine =>
      some s!"5121 перемаркировка УКМ: '{it.goodRaw}' (вино наливом / виноматериал) is excluded from mandatory UKM marking under ст. 175 п. 3 подп. 1); ст. 538 п. 3 подп. 3) UKM re-marking exclusion does not apply"
    | .nonUkmBeer =>
      some s!"5121 перемаркировка УКМ: '{it.goodRaw}' (пиво / пивной напиток) is excluded from mandatory UKM marking under ст. 175 п. 3 подп. 1); ст. 538 п. 3 подп. 3) UKM re-marking exclusion does not apply"
    | .nonUkmTobacco =>
      some s!"5121 перемаркировка УКМ: '{it.goodRaw}' (табачные изделия) uses identification means (средства идентификации) under ст. 175 п. 3 подп. 2), not UKM; ст. 538 п. 3 подп. 3) UKM re-marking exclusion does not apply"
    | .unknown =>
      some s!"5121 перемаркировка УКМ: good '{it.goodRaw}' not recognised under ст. 175 п. 3 / ст. 537 п. 6 (expected spirits/vodka/alcohol or wine)"
    | .spirits | .wine =>
      if taxBaseMl it <= 0 then none
      else if remarkingExcludedSubstantive it then
        if !it.strictCitation then
          some "5121 перемаркировка УКМ: ст. 538 п. 3 подп. 3) exclusion (0 KZT) applied substantively to ст. 175 п. 3 подп. 1) UKM-marked alcohol; both official texts (RU 'пункте 2 статьи 175', KZ '175-бабының 2-тармағында') cite art. 175(2) (persons) instead of art. 175(3)(1) (goods)"
        else
          some "5121 перемаркировка УКМ: strictCitation=true applied; under a literal reading of ст. 538 п. 3 подп. 3) (RU 'пункте 2 статьи 175', KZ '175-бабының 2-тармағында'), art. 175(2) lists only persons and no excisable goods, leaving full art. 537(6)(1) excise due on re-marking"
      else none

/-! ## Hand-checked statute guards (tax year 2026) -/

private def sampleSpirits (priorPaid isNew strict : Bool) (op : UkmOp := .remarking) (emerg destr : Bool := false) : UkmItem :=
  { goodRaw := "spirits", good := .spirits, op := op, volMl := 10000000, abvBp := 4000,
    pureAlcMlOpt := none, isNewSampleUkm := isNew, priorExcisePaid := priorPaid,
    dueToEmergency := emerg, hasDestructionAct := destr, strictCitation := strict }

private def sampleWine (priorPaid isNew strict : Bool) : UkmItem :=
  { goodRaw := "wine", good := .wine, op := .remarking, volMl := 50000000, abvBp := 0,
    pureAlcMlOpt := none, isNewSampleUkm := isNew, priorExcisePaid := priorPaid,
    dueToEmergency := false, hasDestructionAct := false, strictCitation := strict }

-- 10,000 L of 40% vodka = 4,000 L pure alcohol × 2,805 KZT/L = 11,220,000 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard baseExcise26 (sampleSpirits true true false) == 11220000
-- Substantive reading with prior excise paid & new-sample UKM -> excluded (0 KZT)
#guard ukmExciseDue (sampleSpirits true true false) == 0
-- Literal shifted-citation reading -> repeat excise due (11,220,000 KZT)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ukmExciseDue (sampleSpirits true true true) == 11220000
-- Prior excise NOT paid -> full excise due (11,220,000 KZT)
#guard ukmExciseDue (sampleSpirits false true false) == 11220000
-- Not new-sample UKM -> full excise due (11,220,000 KZT)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ukmExciseDue (sampleSpirits true false false) == 11220000

-- 50,000 L bottled wine × 38 KZT/L = 1,900,000 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard baseExcise26 (sampleWine true true false) == 1900000
#guard ukmExciseDue (sampleWine true true false) == 0
#guard ukmExciseDue (sampleWine true true true) == 1900000
#guard ukmExciseDue (sampleWine false true false) == 1900000

-- Art. 538(2) & art. 543(1)-(2): spoiled & lost UKM
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ukmExciseDue (sampleSpirits true true false .spoiledUkm false false) == 11220000
#guard ukmExciseDue (sampleSpirits true true false .spoiledUkm false true) == 0
#guard ukmExciseDue (sampleSpirits true true false .spoiledUkm true false) == 0
#guard ukmExciseDue (sampleSpirits true true false .lostUkm false false) == 11220000
-- Destruction act (art. 543(2)(2)) applies only to spoiled UKM, NOT lost UKM:
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ukmExciseDue (sampleSpirits true true false .lostUkm false true) == 11220000
#guard ukmExciseDue (sampleSpirits true true false .lostUkm true false) == 0

-- Non-UKM goods excluded under art. 175(3)(1)-(2)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard parseUkmGood "wineBulk" == .nonUkmBulkWine
#guard parseUkmGood "beer" == .nonUkmBeer
#guard parseUkmGood "cigarettes" == .nonUkmTobacco

end KzGlobal.Y2026.Req48Ukm538
