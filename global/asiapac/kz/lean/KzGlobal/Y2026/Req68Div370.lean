import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Kazakhstan 2026: PIT on individual dividends and exemption for previously taxed CFC dividends (art. 370(15))

Worker: 4 Neon (mfx68).

## Official sources (tax year 2026)
* Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII, in force 1 January 2026 per art. 848(1):
  - Russian official text: `https://old.adilet.zan.kz/rus/docs/K2500000214`; held copy
    `global/y2026/workB/fetch/kz/tc2025.html.txt`
    (SHA-256 `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`;
    matches held DOCX `KZ-TaxCode2025-RU.docx`, SHA-256 `20df3c882be3098ae0010f72320d91723973ade7fc347ffe7653152440b9b03d`).
  - Kazakh official text: `https://old.adilet.zan.kz/kaz/docs/K2500000214`
    (fetched 2026-12-04, SHA-256 `838f3b2df301c99840d305e7687715f697260e69cf79c7b65b88abf716df30e4`;
    matches held DOCX `KZ-TaxCode2025-KK.docx`, SHA-256 `9b0c43b08803cb2599f0f449f17bc1bbba9b12bd630c6f46efad81bbd47e8aff`).
* Law on the Republican Budget for 2026–2028 No. 239-VIII art. 7(4): 2026 MRP = `4 325` KZT.
* Level: central (republican) individual income tax (OECD 1100); no sub-national rate applies.

## Operative statutory provisions (tax year 2026)
* **Art. 363(3)** (RU and KK identical; 2026 MRP = 4 325 KZT, threshold 230 000 MRP = 994 750 000 KZT):
  - RU: «Доход в виде дивидендов, полученный за календарный год: до 230 000-кратного месячного расчетного показателя
    (включительно) — 5 процентов; свыше 230 000-кратного месячного расчетного показателя — сумма налога с облагаемого
    дохода в размере 230 000-кратного месячного расчетного показателя + 15 процентов с суммы, превышающей его.»
  - KK: «Күнтізбелік жыл ішінде алынған дивидендтер түріндегі кіріс: айлық есептік көрсеткіштің 230 000 еселенген
    мөлшеріне дейін (қоса алғанда) — 5 пайыз; ... 15 пайыз.»
* **Art. 370(15)** (non-taxable individual income — bilingual cross-reference divergence):
  - RU: «15) дивиденды, распределенные из финансовой прибыли (или ее части) контролируемой иностранной компании
    и (или) иностранной компании, входящих в единую организационную структуру консолидированной группы, ранее
    обложенные индивидуальным подоходным налогом согласно статье 399 настоящего Кодекса;»
  - KK: «15) осы Кодекстің 339-бабына сәйкес бұрын жеке табыс салығы салынған, шоғырландырылған топтың бірыңғай
    ұйымдық құрылымына кіретін бақыланатын шетелдік компанияның және (немесе) шетелдік компанияның қаржылық
    пайдасынан (немесе оның бір бөлігінен) бөлінген дивидендтер;»
  - Note: in contrast, art. 371(2)(17) correctly cites art. 399 in both Russian («статьей 399») and Kazakh («399-бабына»).
* **Art. 399(1)** (RU and KK identical):
  - RU: «Суммарная прибыль контролируемых иностранных компаний или постоянных учреждений контролируемых иностранных
    компаний, рассчитанная с учетом положений настоящей статьи и статьи 335 настоящего Кодекса, включается в годовой
    доход физического лица – резидента и облагается индивидуальным подоходным налогом в Республике Казахстан.»
* **Art. 339(1)** (RU and KK identical — corporate business loss carry-forward, NOT PIT on CFC profit):
  - RU: «Убытком от предпринимательской деятельности признается отрицательное значение... переносится последовательно
    на последующие десять налоговых периодов...»
  - KK: «339-бап. Кәсіпкерлік қызметтен болатын залал ...»
* **Art. 371(1), (2)(6), art. 377, art. 405(1)(7), art. 411(5), art. 412(2)**:
  - Resident individual's domestic and foreign-source dividends are aggregated over the calendar year and taxed under
    the art. 363(3) progressive dividend schedule (5 % up to 230 000 MRP, 15 % above).
* **Art. 436(13)**:
  - Dividends on securities included as of the accrual date in the official list of stock exchanges operating in
    Kazakhstan (KASE / AIX) and meeting Government active-trading criteria reduce taxable dividend income.

## Statutory conditions and modelling status
| Condition | Citation | Status |
|---|---|---|
| Individual taxpayer (not legal entity) | art. 370 | Modelled (`g.entity != .company`) |
| Resident individual of Kazakhstan | art. 399(1) | Input flag (`resident` / `isResident`, default `true`) |
| Dividends distributed from financial profit of a CFC / foreign company | art. 370(15) | Input flag (`dividendsFromCfcProfit` / `isCfcProfitDistribution`, default `true` when art. 399 amount/flag supplied) |
| Company in a single organisational structure of a consolidated group | art. 370(15) | Input flag (`inConsolidatedGroup`, default `true` when art. 399 amount/flag supplied) |
| Previously taxed to PIT under art. 399 | art. 370(15) RU | Input amount (`dividendsPreviouslyTaxedArt399` / `previouslyTaxedDividends` / `kzDividendsTaxedArt399`) or flag (`previouslyTaxedArt399` / `taxedUnderArt399`) |
| Official language version (RU art. 399 vs KK art. 339) | art. 370(15) RU vs KK | Input flag (`statuteLanguage` `"ru"`/`"kk"`, or `useKazakhText`) |
| 5 % to 230 000 MRP (994 750 000 KZT), 15 % above, aggregated over calendar year | art. 363(3), art. 411(5) | Modelled (marginal above household & domestic `incomes` dividends) |
| Listed actively-traded KZ exchange securities dividend reduction | art. 436(13) | Input amount (`kaseTradedDividends` / `exchangeListedTradedDividends`) |
| CFC profit computation & art. 399(2)-(8) exemptions (effective tax rate / treaty) | art. 399(2)-(8) | Not modelled (flagged in `unsupported`) |
| Foreign tax credit on foreign dividend withholding tax | art. 413 | Not modelled (flagged in `unsupported`) |
| Non-resident withholding tax rates (art. 682) | art. 682 | Not modelled here (flagged when `resident = false`) |

## Inputs
* **Adult-level dividends** (`household.adults[i].dividends`, Int KZT — not read by `Y2026.Pit` or `Y2026.Capital`):
  - Per-adult optional keys (fall back to `household` then root):
    - `dividendsPreviouslyTaxedArt399` / `previouslyTaxedDividends` / `kzDividendsTaxedArt399` (Int, KZT)
    - `previouslyTaxedArt399` / `taxedUnderArt399` (Bool, default `false`: when `true` and no explicit amount, covers the full dividend)
    - `dividendsFromCfcProfit` / `isCfcProfitDistribution` (Bool, default `true`)
    - `inConsolidatedGroup` (Bool, default `true`)
    - `resident` / `isResident` (Bool, default `true`)
    - `kaseTradedDividends` / `exchangeListedTradedDividends` (Int, KZT, default `0`)
    - `statuteLanguage` / `divStatuteLanguage` (String: `"ru"` default; `"kk"` / `"kz"` / `"kaz"` for Kazakh text)
    - `useKazakhText` (Bool, default `false`: alias for `statuteLanguage = "kk"`)
* **Foreign dividends in `g.incomes`** (`i.kind == .dividend && i.foreign`, not read by `Y2026.Capital`):
  - Reads per-item optional keys from `raw.incomes[idx]` (falling back to `household` / root) with the same keys above.
* **Structured `cfcDividends` / `dividendItems` array** on `household` or root:
  - Each object uses `amount` / `dividends` plus the same optional keys above.
* **Household-level `household.dividends` + `kzDividendsTaxedArt399`** (already handled under RU text in `Y2026.Pit`):
  - Under RU text with qualifying conditions, adds `0` (no double-counting).
  - Under Kazakh text (`statuteLanguage = "kk"` / `useKazakhText = true`) or when an art. 370(15) condition is explicitly
    negated (`resident = false`, `dividendsFromCfcProfit = false`, `inConsolidatedGroup = false`), computes the exact
    marginal art. 363(3) PIT delta restoring tax on the excluded portion.
-/

namespace KzGlobal.Y2026.Req68Div370
open TaxKernel TaxKernel.Global

/-- Law on the Republican Budget for 2026–2028 No. 239-VIII art. 7(4): MRP 2026 = 4 325 KZT. -/
def mrp26 : Int := 4325

/-- Tax Code 2025 (No. 214-VIII) art. 363(3): 230 000 MRP = 994 750 000 KZT. -/
def divThreshold26 : Int := 230000 * mrp26

/-- Tax Code 2025 (No. 214-VIII) art. 363(3): 5 % up to 230 000 MRP inclusive, 15 % above. -/
def divSched26 : Schedule := Schedule.ofList [(0, 500), (divThreshold26, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem divSched26_valid : TaxKernel.Schedule.wf divSched26 = true := by decide

def hasKey (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

def arrOf (j : Lean.Json) (k : String) : List Lean.Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList
  | _ => []

def boolOpt (j : Lean.Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

def boolOptKeys (j : Lean.Json) (ks : List String) : Option Bool :=
  match ks with
  | [] => none
  | k :: rest =>
    match boolOpt j k with
    | some b => some b
    | none => boolOptKeys j rest

def boolCascade (item hh raw : Lean.Json) (ks : List String) (default : Bool) : Bool :=
  match boolOptKeys item ks with
  | some b => b
  | none =>
    match boolOptKeys hh ks with
    | some b => b
    | none => (boolOptKeys raw ks).getD default

def strOptKeys (j : Lean.Json) (ks : List String) : Option String :=
  match ks with
  | [] => none
  | k :: rest =>
    let s := strField j k
    if s != "" then some s else strOptKeys j rest

def strCascade (item hh raw : Lean.Json) (ks : List String) : String :=
  match strOptKeys item ks with
  | some s => s
  | none =>
    match strOptKeys hh ks with
    | some s => s
    | none => (strOptKeys raw ks).getD ""

def intOptKeys (j : Lean.Json) (ks : List String) : Option Int :=
  match ks with
  | [] => none
  | k :: rest =>
    if hasKey j k then some (intField j k 0) else intOptKeys j rest

def useKazakhText (item hh raw : Lean.Json) : Bool :=
  let lang := strCascade item hh raw ["divStatuteLanguage", "statuteLanguage"]
  if lang == "kk" || lang == "kz" || lang == "kaz" then true
  else if lang == "ru" || lang == "rus" then false
  else boolCascade item hh raw ["useKazakhText"] false

def prevTaxedIntKeys : List String :=
  ["dividendsPreviouslyTaxedArt399", "previouslyTaxedDividends", "kzDividendsTaxedArt399"]

def prevTaxedBoolKeys : List String :=
  ["previouslyTaxedArt399", "taxedUnderArt399"]

def kaseIntKeys : List String :=
  ["kaseTradedDividends", "exchangeListedTradedDividends"]

structure DivEval where
  gross : Int
  claimed399 : Int
  excluded399 : Int
  excludedKase : Int
  taxable : Int
  usedKk : Bool
  nonResident : Bool
  disqualifiedCond : Bool
  deriving Repr, BEq

def evalDivItem (hh raw item : Lean.Json) (grossIn : Int) (pool399 poolKase : Int) :
    DivEval × Int × Int :=
  let gross := pos grossIn
  if gross == 0 then
    ({ gross := 0, claimed399 := 0, excluded399 := 0, excludedKase := 0, taxable := 0,
       usedKk := false, nonResident := false, disqualifiedCond := false }, pool399, poolKase)
  else
    let kk := useKazakhText item hh raw
    let resident := boolCascade item hh raw ["resident", "isResident"] true
    let fromCfc := boolCascade item hh raw ["dividendsFromCfcProfit", "isCfcProfitDistribution"] true
    let inGroup := boolCascade item hh raw ["inConsolidatedGroup"] true
    let (rawClaim399, pool399') :=
      match intOptKeys item prevTaxedIntKeys with
      | some v => (min gross (pos v), pool399)
      | none =>
        match boolOptKeys item prevTaxedBoolKeys with
        | some b => (if b then gross else 0, pool399)
        | none =>
          match boolOptKeys hh prevTaxedBoolKeys with
          | some b => (if b then gross else 0, pool399)
          | none =>
            match boolOptKeys raw prevTaxedBoolKeys with
            | some b => (if b then gross else 0, pool399)
            | none =>
              let take := min gross (pos pool399)
              (take, pos (pool399 - take))
    let qualifies := resident && fromCfc && inGroup
    let excluded399 := if qualifies && !kk then rawClaim399 else 0
    let remAfter399 := pos (gross - excluded399)
    let (rawKase, poolKase') :=
      match intOptKeys item kaseIntKeys with
      | some v => (min remAfter399 (pos v), poolKase)
      | none =>
        let take := min remAfter399 (pos poolKase)
        (take, pos (poolKase - take))
    let taxable := pos (remAfter399 - rawKase)
    ({ gross := gross,
       claimed399 := rawClaim399,
       excluded399 := excluded399,
       excludedKase := rawKase,
       taxable := taxable,
       usedKk := kk && rawClaim399 > 0 && qualifies,
       nonResident := !resident,
       disqualifiedCond := rawClaim399 > 0 && !qualifies },
     pool399', poolKase')

def evalList (hh raw : Lean.Json) (xs : List (Lean.Json × Int)) (pool399 poolKase : Int) :
    List DivEval × Int × Int :=
  match xs with
  | [] => ([], pool399, poolKase)
  | (j, amt) :: rest =>
    let (e, p1, p2) := evalDivItem hh raw j amt pool399 poolKase
    let (es, p1', p2') := evalList hh raw rest p1 p2
    (e :: es, p1', p2')

structure Summary where
  hasActivity : Bool
  priorBase : Int
  addedTaxable : Int
  totalGross : Int
  totalClaimed399 : Int
  totalExcluded399 : Int
  totalExcludedKase : Int
  anyKkDenied : Bool
  anyRuExempt : Bool
  anyNonResident : Bool
  anyDisqualified : Bool
  anyForeign : Bool
  pitClawbackBase : Int
  deriving Repr, BEq

def analyze (g : CanonGlobal) : Summary :=
  if g.entity == .company then
    { hasActivity := false, priorBase := 0, addedTaxable := 0, totalGross := 0,
      totalClaimed399 := 0, totalExcluded399 := 0, totalExcludedKase := 0,
      anyKkDenied := false, anyRuExempt := false, anyNonResident := false,
      anyDisqualified := false, anyForeign := false, pitClawbackBase := 0 }
  else
    let hh := g.household.raw
    let raw := g.raw
    -- Household dividends already handled in Y2026.Pit (with RU art. 399 exclusion via kzDividendsTaxedArt399):
    let hhDiv := pos g.household.dividends
    let pitExcl := min hhDiv (pos ((g.household.int? "kzDividendsTaxedArt399").getD 0))
    let pitTaxedBase := pos (hhDiv - pitExcl)
    -- Domestic incomes dividends already handled in Y2026.Capital:
    let domIncDiv := (g.incomes.filter fun i => i.kind == .dividend && !i.foreign).foldl
      (fun s i => s + pos i.amount) 0
    let priorBase := pitTaxedBase + domIncDiv

    -- If Y2026.Pit applied kzDividendsTaxedArt399 on household.dividends, check whether KK text or
    -- negated statutory conditions (resident/fromCfc/inConsolidatedGroup) disallow that exclusion:
    let hhKk := useKazakhText (.mkObj []) hh raw
    let hhRes := boolCascade (.mkObj []) hh raw ["resident", "isResident"] true
    let hhCfc := boolCascade (.mkObj []) hh raw ["dividendsFromCfcProfit", "isCfcProfitDistribution"] true
    let hhGrp := boolCascade (.mkObj []) hh raw ["inConsolidatedGroup"] true
    let hhQual := hhRes && hhCfc && hhGrp
    let pitClawbackBase := if pitExcl > 0 && (hhKk || !hhQual) then pitExcl else 0
    let hhKkDenied := pitExcl > 0 && hhQual && hhKk
    let hhRuExempt := pitExcl > 0 && hhQual && !hhKk
    let hhDisqual := pitExcl > 0 && !hhQual

    -- Shared household/root pool for explicit int art. 399 amount (only when not already consumed by household.dividends):
    let sharedPool399 :=
      if hhDiv > 0 then
        match intOptKeys hh ["dividendsPreviouslyTaxedArt399", "previouslyTaxedDividends"] with
        | some v => pos v
        | none => (intOptKeys raw ["dividendsPreviouslyTaxedArt399", "previouslyTaxedDividends"]).map pos |>.getD 0
      else
        match intOptKeys hh prevTaxedIntKeys with
        | some v => pos v
        | none => (intOptKeys raw prevTaxedIntKeys).map pos |>.getD 0
    let sharedPoolKase :=
      match intOptKeys hh kaseIntKeys with
      | some v => pos v
      | none => (intOptKeys raw kaseIntKeys).map pos |>.getD 0

    -- 1. Adult-level dividends (household.adults[i].dividends):
    let adultPairs : List (Lean.Json × Int) :=
      (arrOf hh "adults").filterMap fun a =>
        let d := pos (TaxKernel.K.«dividends».int a 0)
        if d > 0 then some (a, d) else none

    -- 2. Foreign dividends in g.incomes (i.kind == .dividend && i.foreign):
    let rawIncomes := arrOf raw "incomes"
    let foreignPairs : List (Lean.Json × Int) :=
      g.incomes.zipIdx.filterMap fun (inc, idx) =>
        if inc.kind == .dividend && inc.foreign && pos inc.amount > 0 then
          let rj := rawIncomes[idx]?.getD (.mkObj [])
          some (rj, pos inc.amount)
        else none

    -- 3. Structured cfcDividends / dividendItems array on household or root:
    let structItems :=
      let a1 := arrOf hh "cfcDividends" ++ arrOf hh "dividendItems"
      let a2 := arrOf raw "cfcDividends" ++ arrOf raw "dividendItems"
      a1 ++ a2
    let structPairs : List (Lean.Json × Int) :=
      structItems.filterMap fun j =>
        let amt :=
          if TaxKernel.K.«amount».hasEntry j then pos (TaxKernel.K.«amount».int j 0)
          else pos (TaxKernel.K.«dividends».int j 0)
        if amt > 0 then some (j, amt) else none

    let allPairs := adultPairs ++ foreignPairs ++ structPairs
    let (evals, _, _) := evalList hh raw allPairs sharedPool399 sharedPoolKase

    let evalGross := evals.foldl (fun s e => s + e.gross) 0
    let evalClaimed := evals.foldl (fun s e => s + e.claimed399) 0
    let evalExcl399 := evals.foldl (fun s e => s + e.excluded399) 0
    let evalExclKase := evals.foldl (fun s e => s + e.excludedKase) 0
    let evalTaxable := evals.foldl (fun s e => s + e.taxable) 0

    let addedTaxable := evalTaxable + pitClawbackBase
    let hasActivity := !allPairs.isEmpty || pitClawbackBase > 0

    { hasActivity := hasActivity,
      priorBase := priorBase,
      addedTaxable := addedTaxable,
      totalGross := evalGross + pitClawbackBase,
      totalClaimed399 := evalClaimed + (if pitClawbackBase > 0 then pitClawbackBase else 0),
      totalExcluded399 := evalExcl399,
      totalExcludedKase := evalExclKase,
      anyKkDenied := hhKkDenied || evals.any (·.usedKk),
      anyRuExempt := hhRuExempt || evals.any (fun e => e.excluded399 > 0),
      anyNonResident := (!hhRes && hhDiv > 0) || evals.any (·.nonResident),
      anyDisqualified := hhDisqual || evals.any (·.disqualifiedCond),
      anyForeign := !foreignPairs.isEmpty,
      pitClawbackBase := pitClawbackBase }

def marginalDivTax (priorBase addedTaxable : Int) : Int :=
  if addedTaxable <= 0 then 0
  else
    divSched26.tax Rule.unitHalfUp (pos priorBase + pos addedTaxable) -
    divSched26.tax Rule.unitHalfUp (pos priorBase)

def runCharge (g : CanonGlobal) : List Charge :=
  let s := analyze g
  if !s.hasActivity then []
  else
    let label :=
      if s.anyKkDenied then
        "ИПН с дивидендов (ст. 363 п. 3; каз. ред. ст. 370 пп. 15) ссылается на ст. 339 вместо ст. 399)"
      else if s.totalExcluded399 > 0 then
        "ИПН с дивидендов (ст. 363 п. 3; освобождение по ст. 370 пп. 15) / ст. 399)"
      else
        "ИПН с дивидендов (5 % до 230 000 МРП, 15 % свыше; ст. 363 п. 3)"
    let stat :=
      if s.anyKkDenied then
        "Налоговый кодекс РК 2025 (№ 214-VIII, в действии с 01.01.2026) ст. 363 п. 3 (5 % до 230 000 МРП = 994 750 000 тенге, 15 % свыше); каз. текст ст. 370 пп. 15) ссылается на ст. 339 (убыток) вместо ст. 399 (прибыль КИК)"
      else if s.totalExcluded399 > 0 then
        "Налоговый кодекс РК 2025 (№ 214-VIII, в действии с 01.01.2026) ст. 363 п. 3, ст. 370 пп. 15) (рус. ред.: освобождение дивидендов из прибыли КИК, ранее обложенных ИПН по ст. 399; каз. ред. ссылается на ст. 339)"
      else
        "Налоговый кодекс РК 2025 (№ 214-VIII, в действии с 01.01.2026) ст. 363 п. 3, ст. 371 п. 1–2, ст. 411 п. 5 (5 % до 230 000 МРП = 994 750 000 тенге, 15 % свыше; МРП 2026 = 4 325)"
    [charge .pit label s.addedTaxable pos (fun b => marginalDivTax s.priorBase b)
      (event := "dividends") (level := .central) (statute := stat)]

def family : Family :=
  { name := "1100 PIT on dividends and art. 370(15) CFC previously-taxed exemption (2026)",
    covers := [.pit],
    run := fun _ g _ => runCharge g }

def unsupported (g : CanonGlobal) : List String :=
  let s := analyze g
  let bilingual :=
    if s.anyKkDenied then
      ["1100 ИПН с дивидендов (ст. 370 пп. 15)): Kazakh official text applied (cites art. 339 business losses instead of art. 399 CFC PIT); art. 399 previously-taxed dividend exemption not applied; Russian official text cites art. 399"]
    else if s.anyRuExempt then
      ["1100 ИПН с дивидендов (ст. 370 пп. 15)): Russian official text applied (exempts CFC dividends previously taxed to PIT under art. 399); Kazakh official text cites art. 339 (business losses); art. 399(2)-(8) CFC calculation and art. 413 foreign tax credit not modelled"]
    else []
  let nonRes :=
    if s.anyNonResident then
      ["1100 ИПН с дивидендов: resident=false disables art. 370(15)/art. 399 exemption; non-resident WHT rates under art. 682 are not modelled in this family"]
    else []
  let ftc :=
    if s.anyForeign && !s.anyRuExempt && !s.anyKkDenied then
      ["1100 ИПН с дивидендов (иностранный источник): taxed under art. 363(3) and art. 411(5); art. 413 foreign tax credit not modelled"]
    else []
  bilingual ++ nonRes ++ ftc

/-! ## Hand-checked statute guards -/

private def mkHH (hhJson : Lean.Json) (rawExtra : List (String × Lean.Json) := [])
    (hhDiv : Int := 0) (incomes : List Income := []) : CanonGlobal :=
  let raw := Lean.Json.mkObj ([("household", hhJson)] ++ rawExtra)
  { id := "t", year := 2026, entity := .household,
    household := { id := "t", year := 2026, dividends := hhDiv, raw := hhJson },
    incomes := incomes, raw := raw }

-- 1. Brief example KZ_div370: adults=[{age:45, wages:0, dividends:5000000}] -> 5 % = 250 000 KZT
private def exDiv370 : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("age", 45), ("wages", 0), ("dividends", 5000000)]])])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exDiv370).map (·.due) == [250000]

-- 2. Art. 370(15) RU text: full 5 000 000 previously taxed under art. 399 -> 0 KZT
private def exDiv370RuFlag : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("age", 45), ("wages", 0), ("dividends", 5000000), ("previouslyTaxedArt399", true)]])])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exDiv370RuFlag).map (·.due) == [0]

private def exDiv370RuAmt : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("age", 45), ("wages", 0), ("dividends", 5000000), ("dividendsPreviouslyTaxedArt399", 5000000)]])])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exDiv370RuAmt).map (·.due) == [0]

-- 3. Art. 370(15) KK text (art. 339 mismatch): exemption does not apply -> 250 000 KZT (delta = 250 000 KZT)
private def exDiv370Kk : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("statuteLanguage", "kk"), ("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("age", 45), ("wages", 0), ("dividends", 5000000), ("previouslyTaxedArt399", true)]])])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exDiv370Kk).map (·.due) == [250000]

-- 4. Partial exemption: 5 000 000 dividends, 2 000 000 previously taxed under art. 399
--    RU: 5 % * 3 000 000 = 150 000 KZT; KK: 5 % * 5 000 000 = 250 000 KZT
private def exPartialRu : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("dividends", 5000000), ("dividendsPreviouslyTaxedArt399", 2000000)]])])
private def exPartialKk : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("useKazakhText", true), ("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("dividends", 5000000), ("dividendsPreviouslyTaxedArt399", 2000000)]])])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exPartialRu).map (·.due) == [150000]
#guard (runCharge exPartialKk).map (·.due) == [250000]

-- 5. Statutory condition checks: non-resident or non-CFC or outside consolidated group -> no art. 370(15) exemption
private def exNonRes : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("dividends", 5000000), ("previouslyTaxedArt399", true), ("resident", false)]])])
private def exNonCfc : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("dividends", 5000000), ("previouslyTaxedArt399", true), ("dividendsFromCfcProfit", false)]])])
private def exNoGroup : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("dividends", 5000000), ("previouslyTaxedArt399", true), ("inConsolidatedGroup", false)]])])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exNonRes).map (·.due) == [250000]
#guard (runCharge exNonCfc).map (·.due) == [250000]
#guard (runCharge exNoGroup).map (·.due) == [250000]

-- 6. Art. 363(3) 230 000 MRP (994 750 000 KZT) bracket boundary:
--    At 994 750 000: 5 % = 49 737 500 KZT
--    At 1 000 000 000: 49 737 500 + 15 % * 5 250 000 = 50 525 000 KZT
private def exEdge : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("dividends", 994750000)]])])
private def exAbove : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("dividends", 1000000000)]])])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exEdge).map (·.due) == [49737500]
#guard (runCharge exAbove).map (·.due) == [50525000]

-- 7. Art. 436(13) KASE/AIX traded securities dividend reduction (5 000 000 - 3 000 000 = 2 000 000 -> 100 000 KZT)
private def exKase : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[
    Lean.Json.mkObj [("dividends", 5000000), ("kaseTradedDividends", 3000000)]])])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exKase).map (·.due) == [100000]

-- 8. Foreign dividend in g.incomes (not covered by Y2026.Capital): 5 % normal, 0 % RU art. 370(15), 5 % KK
private def exForeign : CanonGlobal :=
  mkHH (Lean.Json.mkObj []) [] 0 [{ kind := .dividend, amount := 5000000, foreign := true }]
private def exForeignRu : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("previouslyTaxedArt399", true)]) [] 0 [{ kind := .dividend, amount := 5000000, foreign := true }]
private def exForeignKk : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("previouslyTaxedArt399", true), ("statuteLanguage", "kk")]) [] 0
    [{ kind := .dividend, amount := 5000000, foreign := true }]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exForeign).map (·.due) == [250000]
#guard (runCharge exForeignRu).map (·.due) == [0]
#guard (runCharge exForeignKk).map (·.due) == [250000]

-- 9. Household-level dividends + kzDividendsTaxedArt399: RU handled by Y2026.Pit (0 extra); KK adds +250 000 delta
private def exHhRu : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("dividends", 5000000), ("kzDividendsTaxedArt399", 5000000)]) [] 5000000
private def exHhKk : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("dividends", 5000000), ("kzDividendsTaxedArt399", 5000000), ("statuteLanguage", "kk")]) [] 5000000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exHhRu).isEmpty
#guard (runCharge exHhKk).map (·.due) == [250000]

-- 10. Ordinary household without adult/foreign dividends emits [] (zero impact on existing rows)
private def exEmpty : CanonGlobal :=
  mkHH (Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", 40), ("wages", 6000000)]])])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCharge exEmpty).isEmpty

end KzGlobal.Y2026.Req68Div370
