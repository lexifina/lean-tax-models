import KzGlobal.Y2026.Subsoil
import TaxKernel.Keys

/-!
# Kazakhstan 2026: Environmental Payment <100 MRP Annual Buyout vs Quarterly Schedule (art. 640(8), art. 640(10))

Model fix for job `mfx71` (Tax year 2026 only: wired into
`KzGlobal.Y2026.plan` (`KzGlobal/Y2026/Model.lean`); the 2025 model is unchanged.

## Official Statutory Sources (Eight Checks)
1. **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII** (in force 2026-01-01),
   official Russian text:
   - URL: `https://old.adilet.zan.kz/rus/docs/K2500000214`
   - Held official copy: `global/y2026/workB/fetch/kz/tc2025.html.txt`
   - SHA-256: `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`
2. **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII** (in force 2026-01-01),
   official Kazakh text:
   - URL: `https://old.adilet.zan.kz/kaz/docs/K2500000214`
   - Fetched: 2026-12-04
   - SHA-256: `789edc2deab344d7c4c41070912d7d03af344e43e7cdc0e679bce73a1ab4f7f7`
3. **Law of the Republic of Kazakhstan on the Republican Budget for 2026–2028 of 8 December 2025 No. 239-VIII**,
   art. 7(4) (2026 monthly calculation index, МРП / АЕК):
   - URL: `https://old.adilet.zan.kz/rus/docs/Z2500000239`
   - Fetched: 2026-12-04
   - SHA-256: `aba0f107c0961015c62ae3fb736c4cf77906975cff37146558bb1ffb0dc5765f`
   - Operative text (art. 7(4)): «4) месячный расчетный показатель (далее – МРП) – 4 325 тенге;»
   - Year in force: **2026** (`mrp26 = 4325` KZT; `100 MRP = 432 500` KZT).

## Verbatim Statutory Provisions (Tax Code 2025 No. 214-VIII, in force 2026-01-01)
- **Art. 637(1)** (Payers):
  «Плательщиками платы являются операторы объектов I, II и III категорий, определенные в соответствии
  с Экологическим кодексом Республики Казахстан.»
- **Art. 637(3)** (Exemption for peasant/farming households under KFH special tax regime):
  «Не являются плательщиками платы налогоплательщики, применяющие специальный налоговый режим для
  крестьянских или фермерских хозяйств, по негативному воздействию на окружающую среду, возникающему
  в результате осуществления деятельности, на которую распространяется специальный налоговый режим
  для крестьянских или фермерских хозяйств.»
- **Art. 640(2)** (Complex Environmental Permit — КЭР — coefficient `0`):
  Coefficient `0` applies to rates within the norms and/or limits set by a Complex Environmental Permit.
- **Art. 640(3)** (2026–2027 special coefficients for payers without КЭР):
  (1) Top-50 Category I emitters: utilities/power producers `0.6` (air), `0.86` (water), `0.1` (row 1.2.4);
      other top-50 payers `2.0`.
  (2) Other Cat I, II, III objects: utilities/power producers `0.3` (air), `0.43` (water), `0.05` (row 1.2.4);
      operators of municipal solid waste landfills `0.2` (row 1.2.1).
- **Art. 640(8)** (Annual buyout for Cat I and II operators with total annual payment < 100 MRP = 432 500 KZT):
  - RU: «8. Плательщики платы, являющиеся операторами объектов I и II категорий, с объемами платежей
    до 100 месячного расчетного показателя в суммарном годовом объеме вправе выкупить нормативы или
    лимиты негативного воздействия на окружающую среду, установленные органом, выдающим разрешительный
    документ. Выкуп нормативов или лимитов производится с полной предварительной оплатой за текущий год
    при оформлении разрешительного документа не позднее 20 марта отчетного налогового периода. При
    получении разрешительного документа после указанного срока выкуп норматива производится не позднее
    20 числа месяца, следующего за месяцем, в котором получен разрешительный документ.»
  - KK: «8. Жиынтық жылдық көлемде төлемдерінің көлемі 100 айлық есептік көрсеткішке дейін І және ІІ
    санаттардағы объектілердің операторлары болып табылатын төлемақы төлеушілер рұқсат беру құжатын
    беретін орган белгілеген қоршаған ортаға теріс әсер ету нормативтерін немесе лимиттерін сатып алуға
    құқылы. Нормативтерді немесе лимиттерді сатып алу ағымдағы жыл үшін толық алдын ала төлем жасалып,
    рұқсат беру құжатын ресімдеу кезінде есепті салықтық кезеңнің 20 наурызынан кешіктірілмей жүргізіледі.
    Рұқсат беру құжаты көрсетілген мерзімнен кейін алынған кезде нормативті сатып алу рұқсат беру құжаты
    алынған айдан кейінгі айдың 20-сынан кешіктірілмей жүргізіледі.»
  - Note on strict `< 100 MRP`: Unlike inclusive ceilings in Tax Code 2025 that explicitly state
    «включительно» / «қоса алғанда», art. 640(8) and art. 642(3) write «до 100 месячного расчетного
    показателя» / «100 айлық есептік көрсеткішке дейін» without «включительно». Modelled as strict
    `< 432 500` KZT (`<= 432 499` KZT), with a clarifying note in `unsupported` when exact `432 500` KZT.
- **Art. 640(10)** (Quarterly current payments — statutory cross-reference defect in BOTH RU and KK):
  - RU: «10. Текущие суммы платы за фактический объем негативного воздействия на окружающую среду
    вносятся плательщиками не позднее 25 числа второго месяца, следующего за отчетным кварталом, за
    исключением плательщиков, указанных в пункте 3 настоящей статьи.»
  - KK: «10. Осы баптың 3-тармағында көрсетілген төлеушілерді қоспағанда, төлеушілер қоршаған ортаға
    теріс әсер етудің іс жүзіндегі көлемі үшін ағымдағы төлемақы сомаларын есепті тоқсаннан кейінгі
    екінші айдың 25-інен кешіктірілмей енгізеді.»
  - Cross-reference defect: Under the 2017 Tax Code (art. 577(3) buyout, art. 577(5) quarterly schedule),
    the quarterly exclusion pointed to point 3 (the `< 100 MRP` buyout). In the 2025 Tax Code (No. 214-VIII),
    the buyout moved to art. 640(8) while 2026–2027 special coefficients occupy art. 640(3), yet art. 640(10)
    still cites `пункте 3` (`3-тармағында`). By contrast, art. 642(2)–(3) (returns) correctly excludes
    `< 100 MRP` payers (filing by 20 March / 20th of following month) from quarterly filing (by 15th of
    2nd month after each quarter).
  - Under the **purposive reading** (default), an eligible art. 640(8) buyout payer pays the upfront buyout
    once (due 20 March / 20th of month after permit) and owes no quarterly current payments.
  - Under the **literal reading** (`art640_10Reading: "literal"` or `literalArt640_10: true`), an art. 640(8)
    buyout payer is not excluded from art. 640(10) and faces both the upfront buyout and the 4 quarterly
    current payments (up to `432 499` KZT duplicate cash-flow exposure, plus optional late-payment `пеня`
    under art. 5(2) and art. 85(1)), while art. 640(3) payers are literally excluded from art. 640(10)
    quarterly due dates (leaving only their underlying annual liability under art. 640(1), (3)).
- **Art. 5(2) & Art. 85(1)** (Late-payment penalty `пеня`):
  `1.25 × NBK base rate / 365` per overdue day (`0.65 × NBK base rate / 365` for horizontal monitoring
  participants).

## Statutory Conditions Table
| Condition | Citation | Status |
|---|---|---|
| Operator of Category I, II, or III object | art. 637(1) | Modelled (`envCategory`, default 1) |
| KFH special tax regime exemption | art. 637(3) | Input flag (`envKfhExempt` / `kfhSpecialRegime`) |
| Complex environmental permit (КЭР) coeff 0 within limits | art. 640(2) | Input flag (`envComplexPermit`, `envWithinPermitLimits` default true) |
| 2026–2027 special coeffs (Top-50, utility/life-support, MSW 0.2) | art. 640(3) | Modelled (`envTop50`, `envLifeSupport`, `envUtility`, `envMunicipalLandfill`) |
| Cat I or II eligibility for annual buyout | art. 640(8) | Modelled (`envCategory` in {1, 2}) |
| Annual volume `< 100 MRP` (`< 432 500` KZT in 2026) | art. 640(8), Budget Law art. 7(4) | Modelled (`permitAnnual < 432500`) |
| Buyout election and upfront deadline (20 March / 20th after permit) | art. 640(8) | Input flag (`envBuyout` / `envPaymentSchedule`, `envPermitAfterMarch20`) |
| Quarterly schedule (25 May, 25 Aug, 25 Nov 2026; 25 Feb 2027) | art. 640(10) | Modelled |
| Art. 640(10) cross-reference (purposive vs literal point 3) | art. 640(10) | Input flag (`art640_10Reading`, `literalArt640_10`) |
| Late-payment penalty (`пеня`) `1.25×` / `0.65×` NBK base rate / 365 | art. 5(2), art. 85(1) | Modelled when `envLateDays > 0` and `nbkBaseRateBp > 0` |
| Local representative body (маслихат) rate multipliers | art. 639 | Not modelled on emission table (supply pre-adjusted fee if applicable) |
| Return filing deadlines (quarterly 15th vs buyout 20 March) | art. 642(2)–(3) | Not a monetary charge (documented in notes) |

## Input Keys (in `company` object, with fallback to top-level line; booleans also accept `company.flags`)
- Backward-compatibility: When none of the keys below are supplied, this family delegates directly to
  `Subsoil.envCharges` (identical output for all existing inputs, including bare lines and `envEmissions`).
- Fee bases:
  - `envEmissions`: same array as `Subsoil.envFee` (`[{medium, pollutant, kg | tonnes}]`)
  - `envAnnualFee` / `envFeeAmount` (Int, KZT): direct annual environmental fee
  - `envPermitAnnualFee` / `envPermitFee` / `envPermitLimitFee` (Int, KZT): annual fee under permit norms/limits for art. 640(8) threshold and buyout amount (defaults to annual fee if omitted)
  - `envQuarterlyFees` (Array of up to 4 Ints, KZT) or `envQ1Fee`..`envQ4Fee` (Int, KZT): quarterly actual fees
  - `envRawMswFee` (Int, KZT): pre-coefficient municipal solid waste landfill fee (art. 640(3) subpara. 2 applies coeff `0.2` when `envMunicipalLandfill = true`)
- Payer & regime flags:
  - `envCategory`: `1` | `2` | `3` or `"I"` | `"II"` | `"III"` (default `1`)
  - `envKfhExempt` / `kfhSpecialRegime` (Bool): art. 637(3) KFH special regime exemption (0 KZT)
  - `envComplexPermit` (Bool): art. 640(2) Complex Environmental Permit (coeff `0` when within limits)
  - `envWithinPermitLimits` (Bool, default `true`): whether emissions are within КЭР norms/limits
  - `envTop50`, `envLifeSupport`, `envUtility`, `envMunicipalLandfill` (Bool): art. 640(3) categories
- Payment schedule & art. 640(10) reading:
  - `envBuyout` / `envAnnualBuyout` (Bool): elect art. 640(8) annual buyout
  - `envPaymentSchedule` (String): `"buyout"` | `"annual"` | `"quarterly"`
  - `envPermitAfterMarch20` (Bool): permit obtained after 20 March (due 20th of following month)
  - `art640_10Reading` (String): `"purposive"` (default) | `"literal"`
  - `literalArt640_10` / `envArt640_10Literal` (Bool): shortcut for `art640_10Reading = "literal"`
- Optional art. 5(2) / art. 85(1) late-payment penalty (`пеня`):
  - `envLateDays` (Int): overdue days
  - `nbkBaseRateBp` (Int): National Bank of Kazakhstan base rate in basis points (e.g. `1650` for 16.50%)
  - `horizontalMonitoring` (Bool, default `false`): `0.65×` instead of `1.25×`
-/

namespace KzGlobal.Y2026.Req71Env640
open TaxKernel TaxKernel.Global

/-- МРП on 1 January 2026: 4 325 KZT (Law No. 239-VIII art. 7(4)). -/
def mrp26 : Int := Subsoil.mrp26

/-- Art. 640(8) threshold: 100 МРП = 432 500 KZT in 2026 (strict `< buyoutLimit26`). -/
def buyoutLimit26 : Int := 100 * mrp26

private def pos (x : Int) : Int := if x > 0 then x else 0

private def jsonObjVal? (g : CanonGlobal) (k : String) : Option Lean.Json :=
  match (Subsoil.cj g).getObjVal? k with
  | .ok v => some v
  | .error _ =>
    match g.raw.getObjVal? k with
    | .ok v => some v
    | .error _ => none

private def hasKey (g : CanonGlobal) (k : String) : Bool :=
  (jsonObjVal? g k).isSome || g.company.flags.contains k

private def jsonToInt? (j : Lean.Json) : Option Int :=
  match j.getInt? with
  | .ok n => some n
  | .error _ =>
    match j.getNum? with
    | .ok n => some (divR .halfUp n.mantissa (10 ^ n.exponent))
    | .error _ => none

private def readInt? (g : CanonGlobal) (k : String) : Option Int :=
  (jsonObjVal? g k).bind jsonToInt?

private def readFirstInt? (g : CanonGlobal) (ks : List String) : Option Int :=
  ks.findSome? (readInt? g)

private def readStr (g : CanonGlobal) (k : String) : String :=
  match jsonObjVal? g k with
  | some j =>
    match j.getStr? with
    | .ok s => s
    | .error _ => ""
  | none => ""

private def readBool? (g : CanonGlobal) (k : String) : Option Bool :=
  match jsonObjVal? g k with
  | some j =>
    match j.getBool? with
    | .ok b => some b
    | .error _ => none
  | none => if g.company.flags.contains k then some true else none

private def readBool (g : CanonGlobal) (k : String) (dflt : Bool := false) : Bool :=
  (readBool? g k).getD dflt

private def readBoolAny (g : CanonGlobal) (ks : List String) : Bool :=
  ks.any (fun k => readBool g k false)

private def readIntArr? (g : CanonGlobal) (k : String) : Option (List Int) :=
  match jsonObjVal? g k with
  | some j =>
    match j.getArr? with
    | .ok arr =>
      if arr.isEmpty then none
      else some (arr.toList.map (fun x => pos ((jsonToInt? x).getD 0)))
    | .error _ => none
  | none => none

/-- Parse object category (art. 637(1), art. 640(8)): 1, 2, or 3 (default 1). -/
def parseCategory (g : CanonGlobal) : Int :=
  match jsonObjVal? g "envCategory" with
  | none => 1
  | some j =>
    match j.getInt? with
    | .ok n => if n == 1 || n == 2 || n == 3 then n else 1
    | .error _ =>
      match j.getStr? with
      | .ok "I" | .ok "1" | .ok "cat1" => 1
      | .ok "II" | .ok "2" | .ok "cat2" => 2
      | .ok "III" | .ok "3" | .ok "cat3" => 3
      | _ => 1

/-- True if any new Req71Env640 input key is present (otherwise delegate unchanged to `Subsoil.envCharges`). -/
def hasReq71Keys (g : CanonGlobal) : Bool :=
  ["envAnnualFee", "envPermitAnnualFee", "envFeeAmount", "envPermitFee", "envPermitLimitFee",
   "envQuarterlyFees", "envQ1Fee", "envQ2Fee", "envQ3Fee", "envQ4Fee", "envRawMswFee",
   "envCategory", "envKfhExempt", "kfhSpecialRegime", "envWithinPermitLimits",
   "envMunicipalLandfill", "envBuyout", "envAnnualBuyout", "envPaymentSchedule",
   "envPermitAfterMarch20", "art640_10Reading", "literalArt640_10", "envArt640_10Literal",
   "envLateDays", "nbkBaseRateBp", "horizontalMonitoring"].any (hasKey g)

/-- Art. 640(8) eligibility: Category I or II operator with positive annual permit fee strictly below 100 MRP. -/
def isBuyoutEligible (cat : Int) (permitAnnual : Int) : Bool :=
  (cat == 1 || cat == 2) && permitAnnual > 0 && permitAnnual < buyoutLimit26

/-- Art. 640(3) coefficient on emissions when КЭР coefficient 0 does not apply. -/
def envCoefNoKer (top50 lifeSupport utility water : Bool) : Int :=
  if lifeSupport && utility then
    if top50 then (if water then 86 else 60) else (if water then 43 else 30)
  else if top50 && !lifeSupport then 200
  else 100

/-- Art. 640(2)–(3) coefficient applied to municipal solid waste landfill fee (row 1.2.1: coeff 0.2). -/
def mswApplyCoef (rawMsw : Int) (kerZero mswLandfill top50 lifeSupport : Bool) : Int :=
  let r := pos rawMsw
  if r == 0 || kerZero then 0
  else if mswLandfill && !top50 then divR .halfUp (20 * r) 100
  else if top50 && !lifeSupport then 2 * r
  else r

/-- Split an annual amount evenly across 4 quarters, placing any remainder (0–3 KZT) in Q4. -/
def splitQuarters (total : Int) : Int × Int × Int × Int :=
  let t := pos total
  let q := t / 4
  let rem := t - 4 * q
  (q, q, q, q + rem)

/-- Art. 5(2) and art. 85(1) late-payment penalty (`пеня`): 1.25× (or 0.65× horizontal monitoring) × NBK base rate / 365 per day. -/
def latePenalty (base : Int) (nbkBaseRateBp : Int) (days : Int) (horizontalMonitoring : Bool) : Int :=
  if base <= 0 || nbkBaseRateBp <= 0 || days <= 0 then 0
  else
    let mult : Int := if horizontalMonitoring then 65 else 125
    divR .halfUp (base * mult * nbkBaseRateBp * days) (100 * 10000 * 365)

private def emissionsFeeCalc (g : CanonGlobal) (kerZero top50 lifeSupport utility : Bool) : Int :=
  (Subsoil.envItems g).foldl (fun acc j =>
    let water := (match j.getObjVal? TaxKernel.K.«medium».name with | .ok v => (v.getStr?).toOption.getD "" | .error _ => "") == "water"
    match Subsoil.envRate j with
    | none => acc
    | some (r, per) =>
      let c := if kerZero then 0 else envCoefNoKer top50 lifeSupport utility water
      let q := Subsoil.envKg j
      acc + divR .halfUp (c * r * mrp26 * q) (100 * 100 * per)) 0

private def explicitQuarters? (g : CanonGlobal) : Option (Int × Int × Int × Int) :=
  match readIntArr? g "envQuarterlyFees" with
  | some xs =>
    let q1 := xs.getD 0 0
    let q2 := xs.getD 1 0
    let q3 := xs.getD 2 0
    let q4 := xs.getD 3 0
    some (q1, q2, q3, q4)
  | none =>
    if ["envQ1Fee", "envQ2Fee", "envQ3Fee", "envQ4Fee"].any (hasKey g) then
      some (pos ((readInt? g "envQ1Fee").getD 0),
            pos ((readInt? g "envQ2Fee").getD 0),
            pos ((readInt? g "envQ3Fee").getD 0),
            pos ((readInt? g "envQ4Fee").getD 0))
    else none

private def quarterlyCharges (q1 q2 q3 q4 : Int) (statute : String) (tag : String) : List Charge :=
  let rows : List (String × Int) :=
    [(s!"{tag} Q1 due 2026-05-25", q1),
     (s!"{tag} Q2 due 2026-08-25", q2),
     (s!"{tag} Q3 due 2026-11-25", q3),
     (s!"{tag} Q4 due 2027-02-25", q4)]
  rows.map fun (ev, amt) =>
    charge .useOfGoods Subsoil.envName amt id id (event := ev) (statute := statute)

private structure EnvState where
  kfhExempt : Bool
  kerZero : Bool
  cat : Int
  top50 : Bool
  lifeSupport : Bool
  utility : Bool
  mswLandfill : Bool
  isArt640_3Payer : Bool
  qExplicit : Option (Int × Int × Int × Int)
  actualTotalRaw : Int
  permitAnnualRaw : Int
  actualTotal : Int
  permitAnnual : Int
  buyoutRequested : Bool
  buyoutEligible : Bool
  useBuyout : Bool
  afterMarch20 : Bool
  isLiteral : Bool
  lateDays : Int
  nbkRateBp : Int
  horizontalMonitoring : Bool

private def computeState (g : CanonGlobal) : EnvState :=
  let kfhExempt := readBoolAny g ["envKfhExempt", "kfhSpecialRegime"]
  let complexPermit := readBool g "envComplexPermit" false
  let withinLimits := readBool g "envWithinPermitLimits" true
  let kerZero := complexPermit && withinLimits
  let top50 := readBool g "envTop50" false
  let lifeSupport := readBool g "envLifeSupport" false
  let utility := readBool g "envUtility" false
  let mswLandfill := readBool g "envMunicipalLandfill" false
  let isArt640_3Payer := !kerZero && (top50 || (lifeSupport && utility) || mswLandfill)
  let cat := parseCategory g
  let emFee := emissionsFeeCalc g false top50 lifeSupport utility
  let rawMsw := pos ((readInt? g "envRawMswFee").getD 0)
  let mswFee := mswApplyCoef rawMsw false mswLandfill top50 lifeSupport
  let computedFee := emFee + mswFee
  let qExplicit := explicitQuarters? g
  let directAnnual := pos ((readFirstInt? g ["envAnnualFee", "envFeeAmount"]).getD 0)
  let permitOverride := (readFirstInt? g ["envPermitFee", "envPermitLimitFee", "envPermitAnnualFee"]).map pos
  let actualTotalRaw :=
    match qExplicit with
    | some (q1, q2, q3, q4) => q1 + q2 + q3 + q4 + mswFee
    | none =>
      if computedFee > 0 then computedFee
      else if directAnnual > 0 then directAnnual
      else permitOverride.getD 0
  let permitAnnualRaw :=
    match permitOverride with
    | some p => p
    | none => if directAnnual > 0 then directAnnual else actualTotalRaw
  let actualTotal := if kerZero then 0 else actualTotalRaw
  let permitAnnual := if kerZero then 0 else permitAnnualRaw
  let sched := readStr g "envPaymentSchedule"
  let buyoutRequested := readBoolAny g ["envBuyout", "envAnnualBuyout"] || sched == "buyout" || sched == "annual"
  let buyoutEligible := isBuyoutEligible cat permitAnnual
  let useBuyout := buyoutRequested && buyoutEligible
  let afterMarch20 := readBool g "envPermitAfterMarch20" false
  let reading := readStr g "art640_10Reading"
  let isLiteral := readBoolAny g ["literalArt640_10", "envArt640_10Literal"] || reading == "literal"
  let lateDays := pos ((readInt? g "envLateDays").getD 0)
  let nbkRateBp := pos ((readInt? g "nbkBaseRateBp").getD 0)
  let horizontalMonitoring := readBool g "horizontalMonitoring" false
  { kfhExempt, kerZero, cat, top50, lifeSupport, utility, mswLandfill, isArt640_3Payer,
    qExplicit, actualTotalRaw, permitAnnualRaw, actualTotal, permitAnnual,
    buyoutRequested, buyoutEligible, useBuyout, afterMarch20, isLiteral,
    lateDays, nbkRateBp, horizontalMonitoring }

def envScheduleCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then []
  else if !hasReq71Keys g then Subsoil.envCharges g
  else
    let st := computeState g
    if st.kfhExempt then []
    else if st.kerZero then
      if st.actualTotalRaw > 0 || st.permitAnnualRaw > 0 then
        [charge .useOfGoods Subsoil.envName st.actualTotalRaw id (fun _ => 0)
          (event := "complex environmental permit (art. 640(2), coeff 0)")
          (statute := "Налоговый кодекс 2025 ст. 640 п. 2 (коэффициент 0 в пределах нормативов/лимитов комплексного экологического разрешения)")]
      else []
    else
      let buyoutDue := if st.afterMarch20 then "due 20th of month after permit" else "due 2026-03-20"
      let buyoutStatute :=
        "Налоговый кодекс 2025 ст. 640 п. 8 (выкуп нормативов/лимитов < 100 МРП = 432 500 тг, операторы I и II категорий, полная предоплата до 20 марта; Закон о республиканском бюджете на 2026–2028 гг. № 239-VIII ст. 7 п. 4: МРП 4 325)"
      let quarterlyStatute :=
        "Налоговый кодекс 2025 ст. 640 п. 10 (текущие суммы платы не позднее 25 числа второго месяца, следующего за отчетным кварталом)"
      let quarterlyLiteralStatute :=
        "Налоговый кодекс 2025 ст. 640 п. 10 (буквальный текст исключает «пункт 3», а не «пункт 8»; текущие платежи не позднее 25 числа второго месяца после квартала)"
      let (q1, q2, q3, q4) :=
        match st.qExplicit with
        | some (a, b, c, d) =>
          let mswAdd := st.actualTotal - (a + b + c + d)
          (a, b, c, d + pos mswAdd)
        | none => splitQuarters st.actualTotal
      let penyaCharge (base : Int) : List Charge :=
        let p := latePenalty base st.nbkRateBp st.lateDays st.horizontalMonitoring
        if p > 0 then
          [charge .useOfGoods "Пеня по плате за негативное воздействие на окружающую среду" base id (fun _ => p)
            (event := s!"late payment penalty ({st.lateDays} days, NBK {st.nbkRateBp} bp)")
            (statute := s!"Налоговый кодекс 2025 ст. 5 п. 2, ст. 85 п. 1 (пеня за просрочку: {if st.horizontalMonitoring then "0,65" else "1,25"} × базовая ставка НБ РК / 365 в день)")]
        else []
      if st.useBuyout && !st.isLiteral then
        [charge .useOfGoods Subsoil.envName st.permitAnnual id id
          (event := s!"annual buyout (art. 640(8), {buyoutDue})")
          (statute := buyoutStatute)]
      else if st.useBuyout && st.isLiteral then
        let buyoutCh :=
          charge .useOfGoods Subsoil.envName st.permitAnnual id id
            (event := s!"annual buyout (art. 640(8), {buyoutDue})")
            (statute := buyoutStatute)
        let qChs :=
          if st.actualTotal > 0 then
            quarterlyCharges q1 q2 q3 q4 quarterlyLiteralStatute "art. 640(10) literal quarterly"
          else []
        [buyoutCh] ++ qChs ++ penyaCharge st.actualTotal
      else if !st.useBuyout && st.isLiteral && st.isArt640_3Payer then
        if st.actualTotal > 0 then
          [charge .useOfGoods Subsoil.envName st.actualTotal id id
            (event := "annual liability (art. 640(3) payer; literally excluded from art. 640(10) quarterly due dates)")
            (statute := "Налоговый кодекс 2025 ст. 640 п. 1, п. 3, п. 10 (плательщики п. 3 буквально исключены из сроков п. 10, но годовое обязательство по п. 1 и п. 3 сохраняется)")]
        else []
      else
        if st.actualTotal > 0 then
          quarterlyCharges q1 q2 q3 q4 quarterlyStatute "quarterly" ++ penyaCharge st.actualTotal
        else []

def family : Family :=
  { name := "5200 плата за негативное воздействие на окружающую среду (2026: выкуп <100 МРП и квартальный график, ст. 640)",
    covers := [],
    run := fun _ g _ => envScheduleCharges g }

def unsupported (g : CanonGlobal) : List String :=
  if g.entity != .company || !hasReq71Keys g then []
  else
    let st := computeState g
    (if st.buyoutRequested && !st.buyoutEligible && !st.kfhExempt && !st.kerZero then
      let reason :=
        if st.cat == 3 then "Category III operator (art. 640(8) applies only to Category I and II operators)"
        else if st.permitAnnual == buyoutLimit26 then "permit annual fee equals 100 MRP = 432 500 KZT (art. 640(8) states «до 100 МРП» without «включительно», modelled as strict < 432 500 KZT)"
        else if st.permitAnnual > buyoutLimit26 then s!"permit annual fee {st.permitAnnual} KZT exceeds 100 MRP = 432 500 KZT"
        else "permit annual fee is 0"
      [s!"5200 плата за эмиссии (ст. 640 п. 8): annual buyout ineligible — {reason}; quarterly schedule (art. 640(10)) applied"]
    else [])
    ++ (if st.useBuyout && st.isLiteral then
      ["5200 плата за эмиссии (ст. 640 п. 10): literal reading applied — art. 640(10) cites point 3 («пункте 3» / «3-тармағында») instead of point 8, so both the art. 640(8) upfront buyout and art. 640(10) quarterly payments are charged"]
    else [])
    ++ (if !st.useBuyout && st.isLiteral && st.isArt640_3Payer && st.actualTotal > 0 then
      ["5200 плата за эмиссии (ст. 640 п. 10): literal reading applied — art. 640(3) payers are literally excluded from art. 640(10) quarterly payment dates, leaving no statutory quarterly schedule"]
    else [])

/-! ## Checks (hand figures from the statute) -/

-- 2026 MRP and 100 MRP threshold (Budget Law No. 239-VIII art. 7(4); Tax Code 2025 art. 640(8))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mrp26 == 4325
#guard buyoutLimit26 == 432500

-- Art. 640(8) eligibility boundaries: Cat I & II < 432 500 KZT; Cat III and >= 432 500 KZT ineligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isBuyoutEligible 1 432499 == true
#guard isBuyoutEligible 2 432499 == true
#guard isBuyoutEligible 1 432500 == false
#guard isBuyoutEligible 2 500000 == false
#guard isBuyoutEligible 3 400000 == false
#guard isBuyoutEligible 1 0 == false

-- Quarterly split preserves exact total
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard splitQuarters 400000 == (100000, 100000, 100000, 100000)
#guard splitQuarters 432499 == (108124, 108124, 108124, 108127)
#guard (let (a, b, c, d) := splitQuarters 432499; a + b + c + d) == 432499
#guard splitQuarters 346000 == (86500, 86500, 86500, 86500)

-- Art. 640(3) subpara. 2 municipal solid waste landfill coefficient 0.2; KER 0; Top-50 2.0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mswApplyCoef 300000 false true false false == 60000
#guard mswApplyCoef 300000 true true false false == 0
#guard mswApplyCoef 300000 false false true false == 600000

-- Art. 5(2) and art. 85(1) late-payment penalty (`пеня`): 400 000 KZT, 16.50% NBK base rate, 90 days
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard latePenalty 400000 1650 90 false == 20342
#guard latePenalty 400000 1650 90 true == 10578
#guard latePenalty 400000 1650 0 false == 0

end KzGlobal.Y2026.Req71Env640

-- B6 statute tests: begin (tenge, 2026, company lines with an ст. 640 input (envCategory); total of the year's charges; expected values by arithmetic from the anchored coefficients and rates (KzGlobal/Anchors.lean), МРП 4 325; not the model's output)
/- ст. 640 п. 3 (2026-2027): top-50 life-support utility objects 0,6 (air) / 0,86 (water); other life-support utility
   objects 0,3 / 0,43; other top-50 objects 2; otherwise 1. ст. 639 п. 2: SOx 20 МРП a tonne; п. 7: copper 26 804 МРП a tonne.
   SOx 10 t (865 000 at coefficient 1): x 0,6 = 519 000; x 0,3 = 259 500; x 2 = 1 730 000; x 1 = 865 000.
   copper 1 t (115 927 300 at 1): x 0,86 = 99 697 478; x 0,43 = 49 848 739. -/
-- provenance: statute (Налоговый кодекс 2025 ст. 640 п. 3, via anchor anchor_KzGlobal_Y2026_Req71Env640_envCoefNoKer; ст. 639 п. 2, п. 7, via anchors anchor_KzGlobal_Y2026_Subsoil_airRates / _waterRates)
#guard ((KzGlobal.Y2026.Req71Env640.envScheduleCharges { id := "k", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("envCategory", 1), ("envTop50", true), ("envLifeSupport", true), ("envUtility", true), ("envEmissions", Lean.Json.arr #[Lean.Json.mkObj [("pollutant", "SOx"), ("tonnes", 10)]])])] }).map (·.due)).foldl (· + ·) 0 == 519000
#guard ((KzGlobal.Y2026.Req71Env640.envScheduleCharges { id := "k", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("envCategory", 1), ("envLifeSupport", true), ("envUtility", true), ("envEmissions", Lean.Json.arr #[Lean.Json.mkObj [("pollutant", "SOx"), ("tonnes", 10)]])])] }).map (·.due)).foldl (· + ·) 0 == 259500
#guard ((KzGlobal.Y2026.Req71Env640.envScheduleCharges { id := "k", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("envCategory", 1), ("envTop50", true), ("envEmissions", Lean.Json.arr #[Lean.Json.mkObj [("pollutant", "SOx"), ("tonnes", 10)]])])] }).map (·.due)).foldl (· + ·) 0 == 1730000
#guard ((KzGlobal.Y2026.Req71Env640.envScheduleCharges { id := "k", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("envCategory", 1), ("envEmissions", Lean.Json.arr #[Lean.Json.mkObj [("pollutant", "SOx"), ("tonnes", 10)]])])] }).map (·.due)).foldl (· + ·) 0 == 865000
#guard ((KzGlobal.Y2026.Req71Env640.envScheduleCharges { id := "k", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("envCategory", 1), ("envTop50", true), ("envLifeSupport", true), ("envUtility", true), ("envEmissions", Lean.Json.arr #[Lean.Json.mkObj [("medium", "water"), ("pollutant", "copper"), ("tonnes", 1)]])])] }).map (·.due)).foldl (· + ·) 0 == 99697478
#guard ((KzGlobal.Y2026.Req71Env640.envScheduleCharges { id := "k", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("envCategory", 1), ("envLifeSupport", true), ("envUtility", true), ("envEmissions", Lean.Json.arr #[Lean.Json.mkObj [("medium", "water"), ("pollutant", "copper"), ("tonnes", 1)]])])] }).map (·.due)).foldl (· + ·) 0 == 49848739
-- B6 statute tests: end
