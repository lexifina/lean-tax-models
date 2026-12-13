import TaxKernel.Global2
import XkGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import XkGlobal.FamilyIds

/-!
# XK 2026: Simplified Quarterly Corporate Income Tax Regime for Small Taxpayers (Law No. 06/L-105 art. 38(2.1))

## Authoritative Official Sources (in force for tax year 2026)
1. **Law No. 06/L-105 on Corporate Income Tax**
   (`LIGJI NR. 06/L-105 PËR TATIMIN NË TË ARDHURAT E KORPORATAVE`, Official Gazette of the Republic of Kosovo
   No. 15 / 19 July 2019; official portal `https://gzk.rks-gov.net/ActDetail.aspx?ActID=20988`, verified unamended
   and in force for 2026).
   - Held official copies in `global/owners/XK/`:
     - Albanian (`cit-06-l-105.pdf`), sha256 `f525727aa8f1ba62f9605d156827a45ae35cc9c9d7f2730dc420ae6d31e9fd51`
     - Serbian (`cit-06-l-105-sr.pdf`), sha256 `a7deb9f823d808e0a17ca14e5219cd1421427a9c11ad95695a8c13d72bc8793e`
     - English (`cit-06-l-105-en.pdf`), sha256 `dc3cd1743ddf59f2e2c10b21ded0ad90bf1d0a5c03ab25f59d28f00dadabd9ef`
2. **MF Administrative Instruction No. 02/2016** (held copy `cit-ai-02-2016.pdf`,
   sha256 `5e752f4e8561cad341a99155ea94682a60781921d02642e516f14927ab8e3989`): quarterly payment deadlines
   (15 Apr, 15 Jul, 15 Oct, 15 Jan), zero-income quarterly declaration requirement, and standard 10% rental deduction.

## Verbatim Operative Provisions (2026)
- **Art. 6(3)**: *"Për tatimpaguesin i cili nuk tatohet në të ardhura reale, të ardhura të tatueshme konsiderohen
  të ardhurat bruto."*
- **Art. 7**: *"Tatimi në të ardhurat e korporatave është dhjetë përqind (10%) e të ardhurave të tatueshme."*
- **Art. 10(4)** (rental standard deduction): *"zbritje nga të ardhurat bruto nga qiraja në një shumë të barabartë me
  dhjetë përqind (10%) të qirave të pranuara"* (for taxpayers not in the rental business opting out of actual records).
- **Art. 31(3)** (WHT on rent): *"Çdo tatimpagues që paguan qira mban tatimin në burim nëntë përqind (9%)"*.
- **Art. 34(1)**: NGOs undertaking commercial activities pay 10% on net commercial profit.
- **Art. 35(1)–(4) & Art. 36(1) & Art. 38(3)**: Taxpayers with annual gross income exceeding EUR 30,000.00 (or who
  opt into real-income taxation under art. 35(3)) must keep full books and remain on real-income taxation for that
  tax period and at least three (3) subsequent tax periods; return to art. 36 requires prior-period gross income
  below EUR 30,000.00 and TAK approval before 1 March (art. 35(4.1)).
- **Art. 38(2.1)** (Albanian, identical in Serbian `do trideset hiljade (30,000.00) evra`, `37.5 evra za tromesečje`):
  *"tatimpaguesi me të ardhura bruto vjetore deri më tridhjetë mijë euro (30,000.00€), i cili nuk kërkohet ose nuk ka
  zgjedhur për të dorëzuar deklaratën vjetore sipas nenit 37 të këtij ligji duhet të bëjë pagesat si në vijim për
  tremujor:"*
  - **2.1.1**: *"tre përqind (3%) të të ardhurave bruto të pranuara nga tregtia, transporti, bujqësia dhe veprimtaritë
    e ngjashme komerciale të çdo tremujori, por jo më pak se tridhjetë e shtatë pikë pesë (37.5) Euro për tremujor;"*
  - **2.1.2**: *"nëntë përqind (9%) të të ardhurave bruto të pranuara, nga shërbimet, veprimtaritë profesionale, të
    zanatit, të argëtimit dhe të ngjashme të çdo tremujori, por jo më pak se tridhjetë e shtatë pikë pesë (37.5) Euro
    për tremujor;"*
  - **2.1.3**: *"dhjetë përqind (10%) të të ardhurave neto të qirasë për tremujor, të zvogëluara nga çdo shumë e
    tatimit të mbajtur në burim gjatë atij tremujori në pajtim me paragrafin 3 të nenit 31 të këtij ligji;"*
  - **2.1.4**: *"nëse një tatimpagues i përshkruar në nënparagrafin 2.1. të këtij neni nuk ka të ardhura në një
    periudhë tremujore, nuk kërkohet pagesë por tatimpaguesi duhet të dorëzojë deklaratën e këstit tremujor për
    periudhën kur nuk ka obligim tatimor."*

## Official Textual Divergences (Albanian/Serbian vs English Published Text)
1. **Quarterly minimum in art. 38(2.1.1) and 38(2.1.2)**:
   - Authentic Albanian/Serbian: **EUR 37.50 per quarter** (EUR 150.00/year for 4 active quarters).
   - English published text: *"but not less than thirty seven point five cents (37.5€) per quarter"* — the words read
     **EUR 0.375/quarter** (EUR 1.50/year), whereas the parenthetical numeral prints `(37.5€)` (delta EUR 148.50/year).
2. **Gross-income threshold in art. 38(2.1)**:
   - Authentic Albanian/Serbian: *"deri më tridhjetë mijë euro (30,000.00€)"* / *"do trideset hiljade (30,000.00) evra"*
     (`<= EUR 30,000`).
   - English published text: *"with annual gross income of thirty thousand (€30.000) Euro"* (omits *"up to"*).

## Statutory Conditions Matrix
| Condition | Provision | Status |
|---|---|---|
| Legal entity (company) | art. 2, art. 38(2.1) | modelled (`g.entity == .company`) |
| Annual gross income <= EUR 30,000 | art. 36(1), art. 38(2.1) | modelled (`turnover`/`revenue`/`grossIncome`/`quarters`) |
| Not required / not opted into art. 37 real-income return | art. 35(3), art. 37(1), art. 38(2.1) | input flags (`realIncomeElected`, `citRegime`, `smallCitRegime`) |
| 3-year real-income lock-in after exceeding EUR 30,000 | art. 35(3), art. 38(3) | input flag (`priorPeriodOver30kLockIn`) |
| TAK approval before 1 March to return after 3-year lock-in | art. 35(4)–(4.1) | input flag (`atkReturnApproved`) |
| NGO commercial activities taxed at 10% net profit | art. 34(1) | input flag (`ngoCommercial`) |
| Activity category (3% trade/transport/agri vs 9% services vs 10% net rent) | art. 38(2.1.1)–(2.1.3) | input flags (`activityType`, category splits, `quarters`) |
| Per-quarter minimum EUR 37.50 on active trade/service quarters | art. 38(2.1.1)–(2.1.2) | modelled (in millieuros, plus EN words reading) |
| Zero-income quarter: EUR 0 tax, quarterly return still required | art. 38(2.1.4) | modelled (`quarters`, `activeQuarters`) |
| Rental 10% standard deduction if not in rental business & no actual records | art. 10(4), art. 38(2.1.3) | input flags (`rentalStandardDeduction`, `inRentalBusiness`, `rentalExpenses`) |
| Rental 9% WHT credit under art. 31(3) | art. 31(3), art. 38(2.1.3) | input flags (`rentalWhtCredit`, `rentalWhtWithheld`) |
| Quarterly filing/payment dates (15 Apr / 15 Jul / 15 Oct / 15 Jan) | art. 38(1), AI 02/2016 | not modelled (annual aggregation of quarterly dues) |

## Input Keys (read from `company` object, falling back to top-level JSON)
- Gross income: `turnover` (kernel `company.turnover`), `revenue`, `grossIncome` (`Int` EUR).
- Category splits (annual, `Int` EUR): `tradeRevenue` / `commercialRevenue`, `serviceRevenue` / `servicesRevenue`,
  `rentalGrossIncome`, `rentalNetIncome`, `rentalExpenses`, `rentalWhtCredit`.
- Rental flags: `rentalWhtWithheld` (`Bool`, default `false`), `rentalStandardDeduction` (`Bool`, default `false`),
  `inRentalBusiness` (`Bool`, default `false`).
- Activity (when single gross-income figure is provided): `activityType` / `businessActivity`
  (`"trade"` [default], `"commercial"`, `"transport"`, `"agriculture"`, `"services"`, `"service"`, `"professional"`,
  `"craft"`, `"vocational"`, `"entertainment"`, `"rental"`, `"rent"`).
- Quarterly breakdown:
  - `quarters`: JSON array of `Int` (gross receipts per quarter under `activityType`) or quarter objects
    `{trade, commercial, services, service, rentalGross, rentalNet, rentalExpenses, rentalWht, rentalWhtWithheld,
      revenue, grossIncome, amount, activity, activityType}`.
  - `activeQuarters`: `Int` (`0..4`; default `4` when annual trade/service gross income > 0, else `0`).
- Regime & exclusions:
  - `smallCitRegime` (`Bool`), `citRegime` (`"small"` | `"real"` | `"ordinary"`),
  - `realIncomeElected` (`Bool`, default `false`),
  - `priorPeriodOver30kLockIn` (`Bool`, default `false`),
  - `atkReturnApproved` (`Bool`, default `true`),
  - `ngoCommercial` (`Bool`, default `false`).
- Textual divergence controls:
  - `textLanguage` (`"sq"` [default] | `"sr"` | `"en"`),
  - `enFloorReading` (`"words"` [default when `textLanguage == "en"`] | `"numerals"`),
  - `enStrictThreshold` (`Bool`, default `false`).
-/

namespace XkGlobal.Y2026.Req86SmallCit
open Lean TaxKernel TaxKernel.Global

def familyName : String :=
  "1200 Tatimi tremujor i korporatave të vogla (neni 38(2.1))"

def taxLabel : String :=
  "Tatimi tremujor i korporatave të vogla (neni 38(2.1))"

/-- Annual gross-income threshold under Law No. 06/L-105 art. 36(1) and art. 38(2.1): EUR 30,000. -/
def grossThresholdEur : Int := 30000

/-- Quarterly minimum in millieuros under authentic SQ/SR text: EUR 37.50 = 37,500 millieuros. -/
def floorMilliAuth : Int := 37500

/-- Quarterly minimum in millieuros under EN words ("thirty seven point five cents"): EUR 0.375 = 375 millieuros. -/
def floorMilliEnWords : Int := 375

/-- Trade/transport/agriculture rate in millieuros per EUR (3% = 30 millieuros/EUR). -/
def tradeRateMilli : Int := 30

/-- Services/professional/craft/entertainment rate in millieuros per EUR (9% = 90 millieuros/EUR). -/
def serviceRateMilli : Int := 90

/-- Rental net-income rate in millieuros per EUR (10% = 100 millieuros/EUR). -/
def rentalRateMilli : Int := 100

private def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

private def hasKey2 (p s : Json) (k : String) : Bool :=
  hasKey p k || hasKey s k

private def strField2 (p s : Json) (k : String) (dflt : String := "") : String :=
  if hasKey p k then strField p k
  else if hasKey s k then strField s k
  else dflt

private def intField2 (p s : Json) (k : String) (dflt : Int := 0) : Int :=
  if hasKey p k then intField p k dflt
  else if hasKey s k then intField s k dflt
  else dflt

private def boolField2 (p s : Json) (k : String) (dflt : Bool := false) : Bool :=
  if hasKey p k then boolField p k dflt
  else if hasKey s k then boolField s k dflt
  else dflt

private def arrField2 (p s : Json) (k : String) : Array Json :=
  if hasKey p k then arrField p k
  else arrField s k

inductive ActivityKind where
  | trade
  | services
  | rental
  deriving Repr, BEq, Inhabited

def parseActivity (raw : String) : ActivityKind :=
  match raw.toLower with
  | "services" | "service" | "professional" | "craft" | "vocational"
  | "entertainment" | "sherbime" | "shërbime" | "usluge" => .services
  | "rental" | "rent" | "qira" | "zakup" => .rental
  | _ => .trade

structure QuarterEntry where
  trade : Int := 0
  services : Int := 0
  rentalGross : Int := 0
  rentalNetOpt : Option Int := none
  rentalExpenses : Int := 0
  rentalWhtOpt : Option Int := none
  rentalWhtWithheld : Bool := false
  deriving Repr, Inhabited

/-- The language version of Law No. 06/L-105 a reading follows (L057, reviewer D4 2026-12-12: was a String compared with
`"en"`; any other value read as the Albanian text). A value outside the list is `other`, read as before (not English)
and reported in the notes. -/
inductive TextLanguage where
  | sq | sr | en | other (text : String)
  deriving Repr, BEq, Inhabited

def TextLanguage.ofString : String → TextLanguage
  | "sq" => .sq | "sr" => .sr | "en" => .en | s => .other s

/-- How the English text's minimum is read: in `words` or `numerals` (L057, reviewer D4 2026-12-12: was a String compared
with `"numerals"`). A value outside the list is `other`, read as words (as before) and reported. -/
inductive EnFloorReading where
  | words | numerals | other (text : String)
  deriving Repr, BEq, Inhabited

def EnFloorReading.ofString : String → EnFloorReading
  | "words" => .words | "numerals" => .numerals | s => .other s

structure SmallCitInput where
  hasGrossSignal : Bool := false
  explicitSmallFlag : Bool := false
  explicitSmallOff : Bool := false
  annualGross : Int := 0
  tradeAnnual : Int := 0
  servicesAnnual : Int := 0
  rentalGrossAnnual : Int := 0
  rentalNetAnnualOpt : Option Int := none
  rentalExpensesAnnual : Int := 0
  rentalWhtAnnualOpt : Option Int := none
  rentalWhtWithheld : Bool := false
  rentalStandardDeduction : Bool := false
  inRentalBusiness : Bool := false
  quarters : Option (List QuarterEntry) := none
  activeQuarters : Int := 4
  activity : ActivityKind := .trade
  citRegime : String := ""
  realIncomeElected : Bool := false
  priorPeriodOver30kLockIn : Bool := false
  atkReturnApproved : Bool := true
  ngoCommercial : Bool := false
  textLanguage : TextLanguage := .sq
  enFloorReading : EnFloorReading := .words
  enStrictThreshold : Bool := false
  deriving Repr, Inhabited

private def parseQuarterJson (j : Json) (defaultAct : ActivityKind)
    (defaultWhtWithheld : Bool) : QuarterEntry :=
  match j with
  | .num n =>
    let v := pos n.mantissa
    -- Handle integer JSON numbers cleanly via intField wrapper fallback
    let amt := match j.getInt? with | .ok i => pos i | .error _ => v
    match defaultAct with
    | .trade => { trade := amt }
    | .services => { services := amt }
    | .rental => { rentalGross := amt, rentalWhtWithheld := defaultWhtWithheld }
  | .obj _ =>
    let actStr :=
      let a := TaxKernel.K.«activityType».str j
      if a != "" then a else TaxKernel.K.«activity».str j
    let act := if actStr != "" then parseActivity actStr else defaultAct
    let hasSplit :=
      TaxKernel.K.«trade».has j || TaxKernel.K.«commercial».has j || TaxKernel.K.«services».has j || TaxKernel.K.«service».has j
      || TaxKernel.K.«rentalGross».has j || TaxKernel.K.«rentalNet».has j
    let t :=
      if TaxKernel.K.«trade».has j then pos (TaxKernel.K.«trade».int j 0)
      else pos (TaxKernel.K.«commercial@amount».int j 0)
    let sv :=
      if TaxKernel.K.«services».has j then pos (TaxKernel.K.«services».int j 0)
      else pos (TaxKernel.K.«service@amount».int j 0)
    let rg := pos (TaxKernel.K.«rentalGross».int j 0)
    let rnOpt :=
      if TaxKernel.K.«rentalNet».has j then some (pos (TaxKernel.K.«rentalNet».int j 0)) else none
    let rexp := pos (TaxKernel.K.«rentalExpenses».int j 0)
    let rwOpt :=
      if TaxKernel.K.«rentalWht».has j then some (pos (TaxKernel.K.«rentalWht».int j 0))
      else if TaxKernel.K.«rentalWhtCredit».has j then some (pos (TaxKernel.K.«rentalWhtCredit».int j 0))
      else none
    let rwFlag := TaxKernel.K.«rentalWhtWithheld».bool j defaultWhtWithheld
    if hasSplit then
      let rgEff := if rg > 0 then rg else match rnOpt with | some rn => rn | none => 0
      { trade := t, services := sv, rentalGross := rgEff, rentalNetOpt := rnOpt,
        rentalExpenses := rexp, rentalWhtOpt := rwOpt, rentalWhtWithheld := rwFlag }
    else
      let singleAmt :=
        if TaxKernel.K.«revenue».has j then pos (TaxKernel.K.«revenue».int j 0)
        else if TaxKernel.K.«grossIncome».has j then pos (TaxKernel.K.«grossIncome».int j 0)
        else if TaxKernel.K.«turnover».has j then pos (TaxKernel.K.«turnover».int j 0)
        else pos (TaxKernel.K.«amount».int j 0)
      match act with
      | .trade => { trade := singleAmt }
      | .services => { services := singleAmt }
      | .rental =>
        { rentalGross := singleAmt, rentalNetOpt := rnOpt, rentalExpenses := rexp,
          rentalWhtOpt := rwOpt, rentalWhtWithheld := rwFlag }
  | _ => {}

def readInput (g : CanonGlobal) : SmallCitInput :=
  let comp := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else Json.null
  let p := if g.entity == .company then comp else g.raw
  let s := g.raw
  let actStr :=
    let a := strField2 p s "activityType" ""
    if a != "" then a else strField2 p s "businessActivity" ""
  let activity := parseActivity actStr
  let citRegime := (strField2 p s "citRegime" "").toLower
  let hasSmallFlag := hasKey2 p s "smallCitRegime"
  let explicitSmallFlag :=
    (hasSmallFlag && boolField2 p s "smallCitRegime" false) || citRegime == "small"
  let explicitSmallOff :=
    (hasSmallFlag && !(boolField2 p s "smallCitRegime" true))
    || citRegime == "real" || citRegime == "ordinary"
  let realIncomeElected := boolField2 p s "realIncomeElected" false
  let priorPeriodOver30kLockIn := boolField2 p s "priorPeriodOver30kLockIn" false
  let atkReturnApproved := boolField2 p s "atkReturnApproved" true
  let ngoCommercial := boolField2 p s "ngoCommercial" false
  let textLanguage := TextLanguage.ofString (strField2 p s "textLanguage" "sq").toLower
  let enFloorReading := EnFloorReading.ofString (strField2 p s "enFloorReading" "words").toLower
  let enStrictThreshold := boolField2 p s "enStrictThreshold" false
  let rentalWhtWithheld := boolField2 p s "rentalWhtWithheld" false
  let rentalStandardDeduction := boolField2 p s "rentalStandardDeduction" false
  let inRentalBusiness := boolField2 p s "inRentalBusiness" false
  let hasQuarters := hasKey2 p s "quarters"
  let qArr := if hasQuarters then arrField2 p s "quarters" else #[]
  let quartersOpt : Option (List QuarterEntry) :=
    if hasQuarters then
      some (qArr.toList.map (parseQuarterJson · activity rentalWhtWithheld))
    else none
  let hasTurnoverKey := hasKey2 p s "turnover" || g.company.turnover > 0
  let hasRevenueKey := hasKey2 p s "revenue"
  let hasGrossKey := hasKey2 p s "grossIncome"
  let topGross :=
    if hasRevenueKey then pos (intField2 p s "revenue" 0)
    else if hasGrossKey then pos (intField2 p s "grossIncome" 0)
    else if hasKey2 p s "turnover" then pos (intField2 p s "turnover" 0)
    else pos g.company.turnover
  let hasSplitKeys :=
    hasKey2 p s "tradeRevenue" || hasKey2 p s "commercialRevenue"
    || hasKey2 p s "serviceRevenue" || hasKey2 p s "servicesRevenue"
    || hasKey2 p s "rentalGrossIncome" || hasKey2 p s "rentalNetIncome"
  let tSplit :=
    if hasKey2 p s "tradeRevenue" then pos (intField2 p s "tradeRevenue" 0)
    else pos (intField2 p s "commercialRevenue" 0)
  let sSplit :=
    if hasKey2 p s "serviceRevenue" then pos (intField2 p s "serviceRevenue" 0)
    else pos (intField2 p s "servicesRevenue" 0)
  let rgSplitRaw := pos (intField2 p s "rentalGrossIncome" 0)
  let rnOpt :=
    if hasKey2 p s "rentalNetIncome" then some (pos (intField2 p s "rentalNetIncome" 0)) else none
  let rgSplit :=
    if rgSplitRaw > 0 then rgSplitRaw
    else match rnOpt with | some rn => rn | none => 0
  let rexpAnnual := pos (intField2 p s "rentalExpenses" 0)
  let rwOpt :=
    if hasKey2 p s "rentalWhtCredit" then some (pos (intField2 p s "rentalWhtCredit" 0)) else none
  let (tradeAnnual, servicesAnnual, rentalGrossAnnual, annualGross) :=
    match quartersOpt with
    | some qs =>
      let qt := qs.foldl (fun acc q => acc + q.trade) 0
      let qsv := qs.foldl (fun acc q => acc + q.services) 0
      let qrg := qs.foldl (fun acc q => acc + q.rentalGross) 0
      (qt, qsv, qrg, qt + qsv + qrg)
    | none =>
      if hasSplitKeys then
        let splitSum := tSplit + sSplit + rgSplit
        if topGross > splitSum then
          let rem := topGross - splitSum
          match activity with
          | .trade => (tSplit + rem, sSplit, rgSplit, topGross)
          | .services => (tSplit, sSplit + rem, rgSplit, topGross)
          | .rental => (tSplit, sSplit, rgSplit + rem, topGross)
        else
          (tSplit, sSplit, rgSplit, splitSum)
      else
        match activity with
        | .trade => (topGross, 0, 0, topGross)
        | .services => (0, topGross, 0, topGross)
        | .rental => (0, 0, topGross, topGross)
  let activeQRaw :=
    if hasKey2 p s "activeQuarters" then intField2 p s "activeQuarters" 4
    else if tradeAnnual + servicesAnnual > 0 then 4
    else 0
  let activeQuarters := max 0 (min 4 activeQRaw)
  let hasGrossSignal :=
    hasQuarters || hasTurnoverKey || hasRevenueKey || hasGrossKey || hasSplitKeys || explicitSmallFlag
  { hasGrossSignal, explicitSmallFlag, explicitSmallOff, annualGross,
    tradeAnnual, servicesAnnual, rentalGrossAnnual, rentalNetAnnualOpt := rnOpt,
    rentalExpensesAnnual := rexpAnnual, rentalWhtAnnualOpt := rwOpt,
    rentalWhtWithheld, rentalStandardDeduction, inRentalBusiness,
    quarters := quartersOpt, activeQuarters, activity, citRegime,
    realIncomeElected, priorPeriodOver30kLockIn, atkReturnApproved, ngoCommercial,
    textLanguage, enFloorReading, enStrictThreshold }

/-- Active quarterly floor in millieuros (EUR 37.50 authentic SQ/SR vs EUR 0.375 EN words reading). -/
def floorMilliOf (inp : SmallCitInput) : Int :=
  if inp.textLanguage == .en && inp.enFloorReading != .numerals then floorMilliEnWords
  else floorMilliAuth

/-- True iff the company qualifies for the Law No. 06/L-105 art. 38(2.1) simplified quarterly CIT regime. -/
def applies (g : CanonGlobal) : Bool :=
  if g.entity != .company then false
  else
    let inp := readInput g
    if !inp.hasGrossSignal then false
    else if inp.explicitSmallOff || inp.realIncomeElected || inp.priorPeriodOver30kLockIn
        || !inp.atkReturnApproved || inp.ngoCommercial then false
    -- Guard existing profit-only company inputs that carry default turnover = 0 without opting into small-CIT zero-income
    else if inp.annualGross == 0 && g.company.profit > 0 && !inp.explicitSmallFlag && inp.quarters.isNone then false
    else if inp.textLanguage == .en && inp.enStrictThreshold then
      inp.annualGross == grossThresholdEur
    else
      inp.annualGross <= grossThresholdEur

private def computeRentalNet (gross : Int) (netOpt : Option Int) (expenses : Int)
    (stdDed : Bool) (inBusiness : Bool) : Int :=
  match netOpt with
  | some n => pos n
  | none =>
    if expenses > 0 then pos (gross - expenses)
    else if stdDed && !inBusiness then
      -- Art. 10(4): 10% standard deduction from gross rental receipts
      pos (gross - divR .halfUp (gross * 10) 100)
    else pos gross

private def computeRentalWht (gross : Int) (whtOpt : Option Int) (withheld : Bool) : Int :=
  match whtOpt with
  | some w => pos w
  | none =>
    -- Art. 31(3): 9% withholding tax on gross rent
    if withheld then divR .halfUp (pos gross * 9) 100
    else 0

structure EvalOutcome where
  chargeVal : Charge
  inp : SmallCitInput
  commServMilli : Int
  rentalTaxMilli : Int
  rentalCreditMilli : Int
  totalDueMilli : Int
  floorApplied : Bool
  zeroQuarters : Int
  excessRentalWht : Int
  mixedTradeAndServices : Bool
  deriving Repr

def evalSmallCit (g : CanonGlobal) : Option EvalOutcome :=
  if !applies g then none
  else
    let inp := readInput g
    let flr := floorMilliOf inp
    let (commServMilli, rentalTaxMilli, rentalCreditMilli, rentalNetTotal,
         floorApplied, zeroQuarters, excessWht, mixedTS) :=
      match inp.quarters with
      | some qs =>
        qs.foldl (fun (acc : Int × Int × Int × Int × Bool × Int × Int × Bool) (q : QuarterEntry) =>
          let (csAcc, rtAcc, rcAcc, rnAcc, flrAcc, zAcc, exAcc, mxAcc) := acc
          let csGross : Int := q.trade + q.services
          let rawCs : Int := q.trade * tradeRateMilli + q.services * serviceRateMilli
          let (qCs, qFlr, qZero) : Int × Bool × Int :=
            if csGross == (0 : Int) then ((0 : Int), false, if q.rentalGross == (0 : Int) then (1 : Int) else (0 : Int))
            else if rawCs < flr then (flr, true, (0 : Int))
            else (rawCs, false, (0 : Int))
          let qRn := computeRentalNet q.rentalGross q.rentalNetOpt q.rentalExpenses
            inp.rentalStandardDeduction inp.inRentalBusiness
          let qRt := qRn * rentalRateMilli
          let qWhtEur := computeRentalWht q.rentalGross q.rentalWhtOpt q.rentalWhtWithheld
          let qWhtMilli := qWhtEur * 1000
          let qRc := min qWhtMilli qRt
          let qEx := pos (qWhtMilli - qRt)
          let qMx : Bool := q.trade > (0 : Int) && q.services > (0 : Int)
          (csAcc + qCs, rtAcc + qRt, rcAcc + qRc, rnAcc + qRn,
           flrAcc || qFlr, zAcc + qZero, exAcc + qEx, mxAcc || qMx)
        ) ((0 : Int), (0 : Int), (0 : Int), (0 : Int), false, (0 : Int), (0 : Int), false)
      | none =>
        let csGross := inp.tradeAnnual + inp.servicesAnnual
        let rawCs := inp.tradeAnnual * tradeRateMilli + inp.servicesAnnual * serviceRateMilli
        let totalFlr := inp.activeQuarters * flr
        let (csM, flrHit) :=
          if csGross == 0 || inp.activeQuarters == 0 then (0, false)
          else if rawCs < totalFlr then (totalFlr, true)
          else (rawCs, false)
        let zq :=
          if inp.rentalGrossAnnual > 0 then 0
          else pos (4 - inp.activeQuarters)
        let rn := computeRentalNet inp.rentalGrossAnnual inp.rentalNetAnnualOpt
          inp.rentalExpensesAnnual inp.rentalStandardDeduction inp.inRentalBusiness
        let rt := rn * rentalRateMilli
        let whtEur := computeRentalWht inp.rentalGrossAnnual inp.rentalWhtAnnualOpt inp.rentalWhtWithheld
        let whtM := whtEur * 1000
        let rc := min whtM rt
        let ex := pos (whtM - rt)
        let mx := inp.tradeAnnual > 0 && inp.servicesAnnual > 0
        (csM, rt, rc, rn, flrHit, zq, ex, mx)
    let totalGrossMilli := commServMilli + rentalTaxMilli
    let totalDueMilli := totalGrossMilli - rentalCreditMilli
    let grossEur := divR .halfUp totalGrossMilli 1000
    let creditEur := divR .halfUp rentalCreditMilli 1000
    let relievedBase := inp.tradeAnnual + inp.servicesAnnual + rentalNetTotal
    let parts : List String :=
      (if inp.tradeAnnual > 0 then ["art. 38(2.1.1) 3% trade/commercial"] else [])
      ++ (if inp.servicesAnnual > 0 then ["art. 38(2.1.2) 9% services"] else [])
      ++ (if inp.rentalGrossAnnual > 0 then ["art. 38(2.1.3) 10% net rent less art. 31(3) WHT"] else [])
      ++ (if zeroQuarters > 0 then ["art. 38(2.1.4) zero-income quarter EUR 0"] else [])
    let detail := if parts.isEmpty then "art. 38(2.1.4)" else String.intercalate "; " parts
    let langTag :=
      if inp.textLanguage == .en && inp.enFloorReading != .numerals then
        " [EN text: 'thirty seven point five cents (37.5€)' words reading EUR 0.375/qtr]"
      else ""
    let stat :=
      s!"Law No. 06/L-105 on CIT art. 6(3), art. 36(1), art. 38(2.1) ({detail}){langTag}"
    let c := charge .cit taxLabel inp.annualGross (fun _ => relievedBase) (fun _ => grossEur)
      (credit := creditEur) (refundable := false) (statute := stat)
    some { chargeVal := c, inp, commServMilli, rentalTaxMilli, rentalCreditMilli,
           totalDueMilli, floorApplied, zeroQuarters, excessRentalWht := excessWht,
           mixedTradeAndServices := mixedTS }

private def baseCitRun (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  match XkGlobal.Corporate.families.find? (fun f => f.id == some XkGlobal.FamilyIds.fam1200TatimiNeTeArdhuratEKorporatave) with
  | some f => f.run args g prev
  | none => []

set_option linter.unusedVariables false in
/-- Replacement for the 2026 ordinary CIT family: suppresses 10% profit CIT when art. 38(2.1) applies,
    while preserving 10% ordinary CIT and all WHT charges verbatim for every other company. -/
def ordinaryCitFamily26 : Family :=
  { name := "1200 Tatimi në të ardhurat e korporatave", id := some XkGlobal.FamilyIds.fam1200TatimiNeTeArdhuratEKorporatave,
    covers := [.cit],
    run := fun args g prev =>
      if g.entity != .company then []
      else if applies g then XkGlobal.Corporate.wht.charges g.company
      else baseCitRun args g prev }

set_option linter.unusedVariables false in
/-- Standalone 2026 charge family for Law No. 06/L-105 art. 38(2.1) simplified quarterly CIT. -/
def family : Family :=
  { name := familyName,
    covers := [.cit],
    run := fun args g prev =>
      match evalSmallCit g with
      | some out => [out.chargeVal]
      | none => [] }

def notes (g : CanonGlobal) : List String :=
  if g.entity != .company then []
  else
    let inp := readInput g
    match evalSmallCit g with
    | some out =>
      let enFloorNote :=
        if inp.textLanguage == .en && inp.enFloorReading != .numerals && out.floorApplied then
          ["1200 XK art. 38(2.1.1)/(2.1.2): EN published text reads 'thirty seven point five cents (37.5€) per quarter' (EUR 0.375/qtr in words vs EUR 37.50/qtr in authentic Albanian/Serbian text and parenthetical numeral; up to EUR 148.50/year divergence across 4 active quarters)"]
        else []
      let zeroQNote :=
        if out.zeroQuarters > 0 then
          ["1200 XK art. 38(2.1.4): no tax payment is required for zero-income quarters, but a quarterly installment declaration must still be filed"]
        else []
      let excessWhtNote :=
        if out.excessRentalWht > 0 then
          ["1200 XK art. 38(2.1.3) & art. 31(3): rental WHT withheld exceeded quarterly 10% net rental tax; non-refundable against other quarterly categories here"]
        else []
      let mixedNote :=
        if out.mixedTradeAndServices then
          ["1200 XK art. 38(2.1.1)/(2.1.2): single EUR 37.50 quarterly minimum applied to combined active trade and service receipts"]
        else []
      let deadlineNote :=
        ["1200 XK art. 38(1)-(2.1): quarterly installment due dates (15 Apr, 15 Jul, 15 Oct, 15 Jan) aggregated to annual total"]
      -- L057/L018 (reviewer D4 2026-12-12): a language or reading outside the lists is reported (read as before)
      let unknownNote :=
        (match inp.textLanguage with
          | .other v => [s!"1200 XK art. 38: textLanguage \"{v}\" is not sq, sr or en: the Albanian text is read"]
          | _ => []) ++
        (match inp.enFloorReading with
          | .other v => [s!"1200 XK art. 38: enFloorReading \"{v}\" is not words or numerals: read as words"]
          | _ => [])
      enFloorNote ++ zeroQNote ++ excessWhtNote ++ mixedNote ++ deadlineNote ++ unknownNote
    | none =>
      if inp.textLanguage == .en && inp.enStrictThreshold && inp.hasGrossSignal
          && inp.annualGross > 0 && inp.annualGross < grossThresholdEur then
        ["1200 XK art. 38(2.1): EN published text omits 'up to' before EUR 30,000 ('annual gross income of thirty thousand (€30.000) Euro'); under enStrictThreshold=true, ordinary 10% CIT applies (authentic Albanian/Serbian text covers gross income <= EUR 30,000)"]
      else []

-- ============================================================================
-- Self-contained unit tests (#guard) verified against Law No. 06/L-105
-- ============================================================================

private def mkTestCompany (compFields : List (String × Json)) (profit : Int := 5000)
    (turnover : Int := 0) : CanonGlobal :=
  let compJson := Json.mkObj ([("profit", Json.num profit)] ++ compFields)
  let rawJson := Json.mkObj [("entity", Json.str "company"), ("company", compJson)]
  { id := "test",
    entity := .company,
    household := { id := "test" },
    company := { profit := profit, turnover := turnover },
    raw := rawJson }

-- 1. Brief example XK_cit38: revenue 25,000, profit 5,000, default trade (3%) -> 750 EUR (not 500 EUR)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [("revenue", Json.num 25000)] 5000 0) with
  | some out => out.chargeVal.base == 25000 && out.chargeVal.due == 750 && out.chargeVal.credit == 0
  | none => false

-- 2. Services activity (art. 38(2.1.2)): revenue 25,000 * 9% = 2,250 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [("revenue", Json.num 25000), ("activityType", Json.str "services")]) with
  | some out => out.chargeVal.due == 2250
  | none => false

-- 3. Threshold boundary: revenue 30,000 qualifies (3% = 900 EUR); revenue 30,001 excluded (ordinary 10% CIT)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [("revenue", Json.num 30000)]) with
  | some out => out.chargeVal.due == 900
  | none => false
#guard applies (mkTestCompany [("revenue", Json.num 30001)]) == false

-- 4. Authentic SQ/SR quarterly floor (art. 38(2.1.1)): revenue 1,000 (4 active quarters) -> 4 * 37.50 = 150 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [("revenue", Json.num 1000)]) with
  | some out => out.chargeVal.due == 150 && out.floorApplied == true
  | none => false

-- 5. EN words text fault ("thirty seven point five cents"): revenue 40 (4 active quarters)
--    SQ/SR: 4 * 37.50 = 150.00 EUR (150,000 millieuros)
--    EN words: 4 * 0.375 = 1.50 EUR (1,500 millieuros -> rounds half-up to 2 EUR; exact delta 148.50 EUR/yr)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [("revenue", Json.num 40), ("textLanguage", Json.str "sq")]) with
  | some out => out.totalDueMilli == 150000 && out.chargeVal.due == 150
  | none => false
#guard match evalSmallCit (mkTestCompany [("revenue", Json.num 40), ("textLanguage", Json.str "en")]) with
  | some out => out.totalDueMilli == 1500 && out.chargeVal.due == 2 && out.floorApplied == true
  | none => false
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [("revenue", Json.num 40), ("textLanguage", Json.str "en"), ("enFloorReading", Json.str "numerals")]) with
  | some out => out.totalDueMilli == 150000 && out.chargeVal.due == 150
  | none => false

-- 6. EN strict threshold text fault (omits "up to"): revenue 25,000 excluded, 30,000 included
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard applies (mkTestCompany [("revenue", Json.num 25000), ("textLanguage", Json.str "en"), ("enStrictThreshold", Json.bool true)]) == false
#guard applies (mkTestCompany [("revenue", Json.num 30000), ("textLanguage", Json.str "en"), ("enStrictThreshold", Json.bool true)]) == true

-- 7. Zero-income quarters (art. 38(2.1.4)): quarters [1000, 0, 500, 20000] trade -> 37.50 + 0 + 37.50 + 600 = 675 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [
    ("quarters", Json.arr #[Json.num 1000, Json.num 0, Json.num 500, Json.num 20000])]) with
  | some out => out.totalDueMilli == 675000 && out.chargeVal.due == 675 && out.zeroQuarters == 1
  | none => false

-- 8. All-zero quarters (art. 38(2.1.4)): [0, 0, 0, 0] -> 0 EUR (no 37.50 floor!)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [
    ("quarters", Json.arr #[Json.num 0, Json.num 0, Json.num 0, Json.num 0])]) with
  | some out => out.chargeVal.due == 0 && out.zeroQuarters == 4
  | none => false

-- 9. Rental income (art. 38(2.1.3) + art. 10(4) + art. 31(3)): 10,000 gross, 10% std deduction -> 9,000 net -> 900 gross tax;
--    with 9% WHT withheld (900) -> 0 EUR due; without WHT -> 900 EUR due (and NO 37.50 floor on small rent!)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [
    ("revenue", Json.num 10000), ("activityType", Json.str "rental"),
    ("rentalStandardDeduction", Json.bool true), ("rentalWhtWithheld", Json.bool true)]) with
  | some out => out.chargeVal.base == 10000 && out.chargeVal.relieved == 9000
      && out.chargeVal.gross == 900 && out.chargeVal.credit == 900 && out.chargeVal.due == 0
  | none => false
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [
    ("revenue", Json.num 100), ("activityType", Json.str "rental")]) with
  | some out => out.chargeVal.due == 10 && out.floorApplied == false
  | none => false

-- 10. Statutory exclusions: realIncomeElected, priorPeriodOver30kLockIn, ngoCommercial, profit-only without turnover
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard applies (mkTestCompany [("revenue", Json.num 25000), ("realIncomeElected", Json.bool true)]) == false
#guard applies (mkTestCompany [("revenue", Json.num 25000), ("priorPeriodOver30kLockIn", Json.bool true)]) == false
#guard applies (mkTestCompany [("revenue", Json.num 25000), ("ngoCommercial", Json.bool true)]) == false
#guard applies (mkTestCompany [] 5000 0) == false

-- 11. Charge well-formedness (due = gross - credit)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalSmallCit (mkTestCompany [
    ("revenue", Json.num 10000), ("activityType", Json.str "rental"),
    ("rentalExpenses", Json.num 2000), ("rentalWhtWithheld", Json.bool true)]) with
  | some out => out.chargeVal.due == out.chargeVal.gross - out.chargeVal.credit
      && out.chargeVal.gross == 800 && out.chargeVal.credit == 800 && out.chargeVal.due == 0
  | none => false

end XkGlobal.Y2026.Req86SmallCit
