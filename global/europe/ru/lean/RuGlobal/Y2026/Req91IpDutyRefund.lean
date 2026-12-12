import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# RU 2026: State Duty on Registration of Computer Programs, Databases and IC Topographies and Refund on Withdrawal (NK RF arts. 333.30, 333.35, 333.40)

Tax year in force: **2026** (federal state duty — NK RF art. 13(1)(10), Chapter 25.3; central level).

## Primary official statutory sources (verified held copies)
1. **Tax Code of the Russian Federation, Part Two** (Налоговый кодекс Российской Федерации, часть вторая,
   Федеральный закон от 05.08.2000 № 117-ФЗ), consolidated through Federal Law of 04.08.2026 № 293-ФЗ:
   - Official URL: `http://kremlin.ru/acts/bank/15925/print` (HTTP 200, retrieved `2026-11-26T18:30:21Z`)
   - Held copies:
     - `global/owners/RU/law/code15925.html.gz`
       (SHA256 `76f4205a6cf498be67a663885fd6bad63d5e68c28195c7ae601fd57c62046d58`)
     - `global/owners/RU/law/code15925.txt.gz`
       (SHA256 `aaffb7fb214dc1f4f1600fd7e5978d6256cdb4cbf63c06411e9cab01035a1080`)
2. **Cross-check (start-of-2026 consolidation through 15.12.2025 № 460-ФЗ)**:
   - Official URL: `http://kremlin.ru/acts/bank/52912/print` (HTTP 200, retrieved `2026-11-26T18:30:24Z`)
   - Held copy: `global/owners/RU/law/code52912.html.gz`
     (SHA256 `a3c484711b7b8a5fb1433c5c5fc7b07846f58235caee63b1aa65caaa4e3f90e4`)
   - Art. 333.30 and Art. 333.40(1)(6) are textually identical across both consolidated texts.

## Operative statutory text (Russian) and 2026 figures
- **NK RF Art. 333.30** (restated by Federal Law of 23.11.2024 № 389-ФЗ, in force for 2026; unified rates for
  organisations and individuals, no numbered paragraphs):
  - Item 1: «за рассмотрение заявки на государственную регистрацию программы для ЭВМ, базы данных или топологии
    интегральной микросхемы и принятие решения по результатам рассмотрения заявки - **5000 рублей**» (`5000` RUB/filing).
  - Item 2: «за рассмотрение заявления правообладателя о внесении изменений в Реестр программ для ЭВМ, Реестр баз
    данных или Реестр топологий интегральных микросхем и принятие решения по результатам рассмотрения заявления -
    **3000 рублей** за каждую программу для ЭВМ, каждую базу данных или каждую топологию интегральной микросхемы»
    (`3000` RUB per object).
  - Item 3: «за рассмотрение заявления о государственной регистрации отчуждения исключительного права на
    зарегистрированные программу для ЭВМ, базу данных или топологию интегральной микросхемы по договору, залога
    такого права по договору или предоставления права использования зарегистрированной топологии интегральной
    микросхемы по договору, о внесении изменений в зарегистрированное распоряжение исключительным правом по
    соответствующему договору либо о прекращении зарегистрированного распоряжения исключительным правом ... -
    **5000 рублей** и дополнительно **3000 рублей** за предусмотренные договором каждую программу для ЭВМ, каждую
    базу данных или каждую топологию интегральной микросхемы свыше одной» (`5000 + 3000 * (objects - 1)` RUB).
  - Item 4: «за рассмотрение заявления о государственной регистрации перехода исключительного права на
    зарегистрированные программу для ЭВМ, базу данных или топологию интегральной микросхемы к другому лицу без
    договора и принятие решения по результатам рассмотрения заявления - **5000 рублей** и дополнительно **3000 рублей**
    за включенные в заявление каждую зарегистрированную программу для ЭВМ, каждую зарегистрированную базу данных
    или каждую зарегистрированную топологию интегральной микросхемы свыше одной» (`5000 + 3000 * (objects - 1)` RUB).
- **NK RF Art. 333.40(1)(6)** (added by Federal Law of 27.12.2009 № 374-ФЗ; unchanged in 2026):
  - «1. Уплаченная государственная пошлина подлежит возврату частично или полностью в случае:
    6) направления заявителю уведомления о принятии его заявления об отзыве заявки на государственную регистрацию
    программы для ЭВМ, базы данных и топологии интегральной микросхемы до даты регистрации (в отношении
    государственной пошлины, предусмотренной **пунктом 1 статьи 330.30** настоящего Кодекса);»
  - Statutory cross-reference defect: the enacted text cites non-existent **Article 330.30** («статьи 330³⁰»)
    instead of **Article 333.30**, and still refers to «пунктом 1» although Federal Law № 389-ФЗ of 23.11.2024
    removed numbered paragraphs from Art. 333.30 (leaving subparagraphs 1–4 directly under the article).
    Chapter 25 contains Art. 330 (insurance tax accounting) and no Art. 330.30 anywhere in the Code.
- **NK RF Art. 333.40(1)(1), (1)(4), (1)(7), (3), (6)**:
  - (1)(1) overpayment: «уплаты государственной пошлины в большем размере, чем это предусмотрено настоящей главой».
  - (1)(4) pre-filing withdrawal: «отказа лиц, уплативших государственную пошлину, от совершения юридически значимого
    действия до обращения в уполномоченный орган (к должностному лицу), совершающий (совершающему) данное юридически
    значимое действие».
  - (1)(7) return without examination: «возвращения заявления о совершении юридически значимого действия и (или)
    документов без их рассмотрения уполномоченным органом (должностным лицом)».
  - (3) filing deadline: «Заявление о возврате излишне уплаченной (взысканной) суммы государственной пошлины может
    быть подано **в течение трех лет** со дня уплаты указанной суммы» (refund within 1 month of filing).
  - (6) offset («зачет») against a similar action within 3 years.
- **NK RF Art. 333.35(1)(12) and (1)(14)** (exemptions, restated by 23.11.2024 № 389-ФЗ, in force 2026):
  - (1)(12): individual WWII veterans/invalids/former camp prisoners/POWs, and a collective of authors/rightholders
    where every member qualifies — exempt for all actions under Art. 333.30 (items 1–4).
  - (1)(14): RF citizen individual who is both author and rightholder applying in their own name, in a listed
    qualifying category (disabled, student, listed combat veteran / SVO participant) — exempt for actions under
    **items 1, 2, and 4** of Art. 333.30 (not item 3).

## Statutory conditions status
| Condition | Citation | Status |
|---|---|---|
| Registration action type (items 1–4) & object count | Art. 333.30(1)–(4) | modelled |
| Unified 2026 rates (5,000 / 3,000 RUB) for entities & individuals | Art. 333.30 (389-ФЗ) | modelled |
| Overpayment excess refund | Art. 333.40(1)(1) | modelled (`paidAmount`) |
| Pre-filing withdrawal full refund | Art. 333.40(1)(4) | modelled (`stage = "withdrawn_pre_filing"`) |
| Return without examination full refund | Art. 333.40(1)(7) | modelled (`stage = "returned_unexamined"`) |
| Authority notice accepting withdrawal of registration application | Art. 333.40(1)(6) | input flag (`withdrawalNoticeIssued`, default `true`) |
| Withdrawal before registration date | Art. 333.40(1)(6) | input flag (`beforeRegistrationDate`, default `true`) |
| Scope restricted to registration application duty (item 1) | Art. 333.40(1)(6) | modelled (`action == .registration`) |
| Enacted cross-reference `art. 330.30(1)` vs intended `art. 333.30(1)` | Art. 333.40(1)(6) | modelled (`crossRefMode`: `"literal_330_30"` default \| `"purposive_333_30"`) |
| Refund application filed within 3 years of payment | Art. 333.40(3) | input flag (`withinThreeYears`, default `true`) |
| 1-month Treasury processing period | Art. 333.40(3) | not modelled (procedural timing) |
| Offset against similar action within 3 years | Art. 333.40(6) | not modelled (`offsetRequested` emits note) |
| Exemption for WWII veterans/invalids or qualifying collective | Art. 333.35(1)(12) | input flag (`exemptWwiVeteran`, individual/qualifying_collective only) |
| Exemption for qualifying RF citizen author-rightholder (items 1, 2, 4) | Art. 333.35(1)(14) | input flag (`exemptAuthorCategory`, individual only, items 1/2/4) |

## New JSON input keys
Read from `company` first when `entity == "company"` (with fallback to top-level JSON), and from top-level JSON
for `entity == "household"`. Inactive (emits no charges or notes) when absent.
- Multi-filing array: `ipRegistrationDuties` (array of filing objects accepting the keys below).
- Single filing object: `ipRegistrationDuty` (object accepting the keys below).
- Flat activation keys: `ipRegistrationDutyActive` (Bool), `ipDutyAction` / `ipRegistrationAction` (String),
  `ipRegistrationFilings` (Int), `ipWithdrawnBeforeRegistration` (Bool).
- Per-filing keys:
  - `action` / `ipDutyAction` / `ipRegistrationAction`: `"registration"` (default, item 1) | `"register_amendment"` (item 2)
    | `"contract_disposal"` (item 3) | `"non_contract_transfer"` (item 4).
  - `filings` / `count` / `ipRegistrationFilings` (Int, default `1`).
  - `objects` / `objectCount` (Int, default `1`, number of programs/databases/IC topographies per filing for items 2–4).
  - `paidAmount` / `dutyPaid` (Int, optional; defaults to statutory duty; excess over statutory duty triggers Art. 333.40(1)(1)).
  - `stage` / `status` / `refundGround`: `"active"` (default) | `"withdrawn_before_registration"` | `"withdrawn_pre_filing"` | `"returned_unexamined"`.
  - Boolean stage shorthands: `withdrawnBeforeRegistration` / `ipWithdrawnBeforeRegistration`, `withdrawnPreFiling`, `returnedUnexamined`.
  - `withdrawalNoticeIssued` (Bool, default `true`), `beforeRegistrationDate` (Bool, default `true`), `withinThreeYears` (Bool, default `true`).
  - `crossRefMode`: `"literal_330_30"` (default: enacted text citing non-existent art. 330.30 -> 0 refund under art. 333.40(1)(6))
    | `"purposive_333_30"` (substitutes intended art. 333.30 item 1 -> 100% refund when conditions are met).
  - `applicantType`: `"company"` | `"individual"` | `"qualifying_collective"` (default inferred from `entity`).
  - `exemptWwiVeteran` / `exemptArt33335_1_12` (Bool, default `false`),
    `exemptAuthorCategory` / `exemptArt33335_1_14` (Bool, default `false`),
    `offsetRequested` (Bool, default `false`).
-/

namespace RuGlobal.Y2026.Req91IpDutyRefund
open TaxKernel TaxKernel.Global Lean

def familyName : String :=
  "6000 Государственная пошлина за регистрацию программ для ЭВМ, баз данных и ТИМС и возврат (ст. 333.30, 333.40 НК РФ)"

def taxLabel : String :=
  "Государственная пошлина за регистрацию программ для ЭВМ, баз данных и ТИМС (ст. 333.30, 333.40 НК РФ)"

private def objField (j : Json) (k : String) : Json :=
  match j.getObjVal? k with
  | .ok v => v
  | .error _ => Json.null

private def normStr (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  let cs := cs.reverse.dropWhile Char.isWhitespace |>.reverse
  (String.ofList cs).toLower

private def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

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

private def optIntField2 (p s : Json) (k : String) : Option Int :=
  if hasKey p k then some (intField p k 0)
  else if hasKey s k then some (intField s k 0)
  else none

inductive IpAction where
  | registration          -- Art. 333.30(1): 5,000 RUB per filing
  | registerAmendment     -- Art. 333.30(2): 3,000 RUB per object
  | contractDisposal      -- Art. 333.30(3): 5,000 + 3,000 * (objects - 1)
  | nonContractTransfer   -- Art. 333.30(4): 5,000 + 3,000 * (objects - 1)
  deriving Repr, DecidableEq, Inhabited, BEq

inductive RefundStage where
  | active
  | withdrawnBeforeRegistration  -- Art. 333.40(1)(6)
  | withdrawnPreFiling           -- Art. 333.40(1)(4)
  | returnedUnexamined           -- Art. 333.40(1)(7)
  deriving Repr, DecidableEq, Inhabited, BEq

inductive CrossRefMode where
  | literal330_30     -- Enacted text verbatim: cites non-existent Art. 330.30 para 1
  | purposive333_30   -- Purposive reading substituting Art. 333.30 item 1
  deriving Repr, DecidableEq, Inhabited, BEq

structure FilingItem where
  action : IpAction := .registration
  filings : Int := 1
  objects : Int := 1
  paidAmount : Option Int := none
  stage : RefundStage := .active
  withdrawalNoticeIssued : Bool := true
  beforeRegistrationDate : Bool := true
  withinThreeYears : Bool := true
  crossRefMode : CrossRefMode := .literal330_30
  applicantType : String := "company"
  exemptWwiVeteran : Bool := false
  exemptAuthorCategory : Bool := false
  offsetRequested : Bool := false
  deriving Repr, Inhabited

structure FilingOutcome where
  scheduleBase : Int
  statutoryDuty : Int
  grossPaid : Int
  refundCredit : Int
  due : Int
  blockedByTypo330_30 : Bool
  statute : String
  deriving Repr, Inhabited

def parseAction (s : String) : IpAction :=
  match normStr s with
  | "register_amendment" | "amendment" | "item2" | "2" => .registerAmendment
  | "contract_disposal" | "contract_alienation_pledge_license" | "alienation" | "pledge" | "license" | "item3" | "3" =>
      .contractDisposal
  | "non_contract_transfer" | "transfer_without_contract" | "item4" | "4" => .nonContractTransfer
  | _ => .registration

def parseStage (p s : Json) : RefundStage :=
  let raw :=
    let r1 := strField2 p s "stage" ""
    if r1 != "" then r1
    else
      let r2 := strField2 p s "status" ""
      if r2 != "" then r2 else strField2 p s "refundGround" ""
  match normStr raw with
  | "withdrawn_before_registration" | "withdrawn" | "art_333_40_1_6" | "333.40(1)(6)" =>
      .withdrawnBeforeRegistration
  | "withdrawn_pre_filing" | "pre_filing" | "art_333_40_1_4" | "333.40(1)(4)" =>
      .withdrawnPreFiling
  | "returned_unexamined" | "returned" | "art_333_40_1_7" | "333.40(1)(7)" =>
      .returnedUnexamined
  | "active" | "filed" | "none" => .active
  | _ =>
      if boolField2 p s "withdrawnPreFiling" false then .withdrawnPreFiling
      else if boolField2 p s "returnedUnexamined" false then .returnedUnexamined
      else if boolField2 p s "withdrawnBeforeRegistration" false
              || boolField2 p s "ipWithdrawnBeforeRegistration" false then .withdrawnBeforeRegistration
      else .active

def parseCrossRefMode (s : String) : CrossRefMode :=
  match normStr s with
  | "purposive_333_30" | "purposive" | "harmonized" | "corrected" | "333.30" => .purposive333_30
  | _ => .literal330_30

/-- Statutory duty per filing under NK RF Art. 333.30 (2026 rates, 23.11.2024 № 389-ФЗ). -/
def dutyPerFiling (action : IpAction) (objects : Int) : Int :=
  let n := max 1 objects
  match action with
  | .registration        => 5000
  | .registerAmendment   => 3000 * n
  | .contractDisposal    => 5000 + 3000 * (n - 1)
  | .nonContractTransfer => 5000 + 3000 * (n - 1)

/-- Art. 333.35(1)(12) and (1)(14) exemption check (individuals / qualifying collectives only). -/
def isExempt (item : FilingItem) : Bool :=
  let atype := normStr item.applicantType
  let elig12 := item.exemptWwiVeteran && (atype == "individual" || atype == "qualifying_collective")
  let elig14 := item.exemptAuthorCategory && atype == "individual" && (item.action != .contractDisposal)
  elig12 || elig14

def actionCitation : IpAction → String
  | .registration        => "НК РФ ст. 333.30 пп. 1 (5 000 руб./заявка, ред. 389-ФЗ)"
  | .registerAmendment   => "НК РФ ст. 333.30 пп. 2 (3 000 руб./объект, ред. 389-ФЗ)"
  | .contractDisposal    => "НК РФ ст. 333.30 пп. 3 (5 000 + 3 000 руб. за каждый объект свыше одного, ред. 389-ФЗ)"
  | .nonContractTransfer => "НК РФ ст. 333.30 пп. 4 (5 000 + 3 000 руб. за каждый объект свыше одного, ред. 389-ФЗ)"

def evaluateFiling (item : FilingItem) : FilingOutcome :=
  let cnt := max 0 item.filings
  let schedBase := dutyPerFiling item.action item.objects * cnt
  let exempt := isExempt item
  let statDuty := if exempt then 0 else schedBase
  let grossPaid := match item.paidAmount with
    | some p => max 0 p
    | none   => statDuty
  let overpay := max 0 (grossPaid - statDuty)
  let overpayRefund := if item.withinThreeYears then overpay else 0
  let dutyPaidPart := min grossPaid statDuty
  let (dutyRefund, blockedByTypo, refundCite) :=
    match item.stage with
    | .active =>
        let c := if overpayRefund > 0 then "; возврат переплаты по ст. 333.40 п. 1 пп. 1, п. 3"
                 else if overpay > 0 && !item.withinThreeYears then "; переплата не возвращена (истёк 3-летний срок, ст. 333.40 п. 3)"
                 else ""
        (0, false, c)
    | .withdrawnPreFiling =>
        if item.withinThreeYears then
          (dutyPaidPart, false, "; полный возврат при отказе до обращения (ст. 333.40 п. 1 пп. 4, п. 3)")
        else
          (0, false, "; отказ до обращения, но истёк 3-летний срок возврата (ст. 333.40 п. 1 пп. 4, п. 3)")
    | .returnedUnexamined =>
        if item.withinThreeYears then
          (dutyPaidPart, false, "; полный возврат при возвращении документов без рассмотрения (ст. 333.40 п. 1 пп. 7, п. 3)")
        else
          (0, false, "; документы возвращены без рассмотрения, но истёк 3-летний срок (ст. 333.40 п. 1 пп. 7, п. 3)")
    | .withdrawnBeforeRegistration =>
        if item.action != .registration then
          (0, false, "; ст. 333.40 п. 1 пп. 6 распространяется только на отзыв заявки на государственную регистрацию (пп. 1 ст. 333.30)")
        else if !item.withdrawalNoticeIssued then
          (0, false, "; нет уведомления о принятии заявления об отзыве заявки (ст. 333.40 п. 1 пп. 6)")
        else if !item.beforeRegistrationDate then
          (0, false, "; отзыв после даты регистрации — возврат по ст. 333.40 п. 1 пп. 6 не применяется")
        else if !item.withinThreeYears then
          (0, false, "; истёк 3-летний срок подачи заявления о возврате (ст. 333.40 п. 3)")
        else
          match item.crossRefMode with
          | .literal330_30 =>
              (0, dutyPaidPart > 0,
               "; ст. 333.40 п. 1 пп. 6 (буквальная редакция): ссылается на несуществующую ст. 330.30 п. 1 вместо ст. 333.30 пп. 1 — возврат 0 руб.")
          | .purposive333_30 =>
              (dutyPaidPart, false,
               "; ст. 333.40 п. 1 пп. 6 (телеологическое прочтение ст. 333.30 пп. 1), п. 3 — возврат уплаченной пошлины 100 %")
  let totalRefund := min grossPaid (overpayRefund + dutyRefund)
  let due := grossPaid - totalRefund
  let exemptCite := if exempt then "; освобождение по ст. 333.35 п. 1" else ""
  { scheduleBase := schedBase
    statutoryDuty := statDuty
    grossPaid := grossPaid
    refundCredit := totalRefund
    due := due
    blockedByTypo330_30 := blockedByTypo
    statute := actionCitation item.action ++ exemptCite ++ refundCite }

private def parseFilingObj (p s : Json) (defaultApplicant : String) : FilingItem :=
  let actionStr :=
    let a1 := strField2 p s "action" ""
    if a1 != "" then a1
    else
      let a2 := strField2 p s "ipDutyAction" ""
      if a2 != "" then a2 else strField2 p s "ipRegistrationAction" "registration"
  let filings :=
    if TaxKernel.K.«filings».has p || TaxKernel.K.«filings».has s then intField2 p s "filings" 1
    else if TaxKernel.K.«count».has p || TaxKernel.K.«count».has s then intField2 p s "count" 1
    else intField2 p s "ipRegistrationFilings" 1
  let objects :=
    if TaxKernel.K.«objects».has p || TaxKernel.K.«objects».has s then intField2 p s "objects" 1
    else intField2 p s "objectCount" 1
  let paidAmount :=
    match optIntField2 p s "paidAmount" with
    | some v => some v
    | none   => optIntField2 p s "dutyPaid"
  let applicantType := strField2 p s "applicantType" defaultApplicant
  let crossRefMode := parseCrossRefMode (strField2 p s "crossRefMode" "literal_330_30")
  { action := parseAction actionStr
    filings := max 0 filings
    objects := max 1 objects
    paidAmount := paidAmount
    stage := parseStage p s
    withdrawalNoticeIssued := boolField2 p s "withdrawalNoticeIssued" true
    beforeRegistrationDate := boolField2 p s "beforeRegistrationDate" true
    withinThreeYears := boolField2 p s "withinThreeYears" true
    crossRefMode := crossRefMode
    applicantType := applicantType
    exemptWwiVeteran := boolField2 p s "exemptWwiVeteran" false || boolField2 p s "exemptArt33335_1_12" false
    exemptAuthorCategory := boolField2 p s "exemptAuthorCategory" false || boolField2 p s "exemptArt33335_1_14" false
    offsetRequested := boolField2 p s "offsetRequested" false }

def readFilings (g : CanonGlobal) : List FilingItem :=
  let primary := if g.entity == .company then objField g.raw "company" else g.raw
  let fallback := g.raw
  let dfltApplicant := if g.entity == .company then "company" else "individual"
  let arr :=
    if TaxKernel.K.«ipRegistrationDuties».has primary then TaxKernel.K.«ipRegistrationDuties».arr primary
    else TaxKernel.K.«ipRegistrationDuties».arr fallback
  if arr.size > 0 then
    arr.toList.map fun elem => parseFilingObj elem fallback dfltApplicant
  else if TaxKernel.K.«ipRegistrationDuty».has primary then
    [parseFilingObj (objField primary "ipRegistrationDuty") fallback dfltApplicant]
  else if TaxKernel.K.«ipRegistrationDuty».has fallback then
    [parseFilingObj (objField fallback "ipRegistrationDuty") fallback dfltApplicant]
  else
    let flatActive :=
      boolField2 primary fallback "ipRegistrationDutyActive" false
      || TaxKernel.K.«ipDutyAction».has primary || TaxKernel.K.«ipDutyAction».has fallback
      || TaxKernel.K.«ipRegistrationAction».has primary || TaxKernel.K.«ipRegistrationAction».has fallback
      || intField2 primary fallback "ipRegistrationFilings" 0 > 0
      || boolField2 primary fallback "ipWithdrawnBeforeRegistration" false
    if flatActive then [parseFilingObj primary fallback dfltApplicant] else []

def charges (g : CanonGlobal) : List Charge :=
  let items := readFilings g
  items.zipIdx.map fun (item, idx) =>
    let out := evaluateFiling item
    let ev := if items.length == 1 then "ip registration duty" else s!"ip registration duty {idx + 1}"
    { oecd := .other
      tax := taxLabel
      event := ev
      level := .central
      bearer := .entity
      base := out.scheduleBase
      relieved := out.statutoryDuty
      gross := out.grossPaid
      credit := out.refundCredit
      due := out.due
      statute := out.statute }

def notes (g : CanonGlobal) : List String :=
  let items := readFilings g
  let typoNotes :=
    if items.any (fun it => (evaluateFiling it).blockedByTypo330_30) then
      ["NK RF art. 333.40(1)(6) cites non-existent art. 330.30 para 1 instead of art. 333.30 item 1: under literal_330_30 mode withdrawal refund is 0 RUB (pass crossRefMode=\"purposive_333_30\" to apply intended refund)"]
    else []
  let offsetNotes :=
    if items.any (·.offsetRequested) then
      ["NK RF art. 333.40(6) offset (зачет) against a future similar action within 3 years is not modelled as a cross-filing ledger transfer"]
    else []
  typoNotes ++ offsetNotes

def family : Family :=
  { name := familyName
    covers := [.other]
    run := fun _ g _ => charges g }

-- ---------------------------------------------------------------------------
-- Unit tests (#guard): independent hand figures from NK RF arts. 333.30, 333.35, 333.40 (2026)
-- ---------------------------------------------------------------------------

private def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

-- 1. Inactive by default on bare RU_duty333 example (zero impact on existing rows)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"RU_duty333\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"RU_duty333\",\"country\":\"RU\",\"year\":2026,\"revenue\":5000000,\"profit\":1000000},\"household\":{\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}]}}") []).isEmpty

-- 2. Item 1 registration filing withdrawn before registration: literal enacted art. 330.30 typo blocks refund -> due = 5,000 RUB
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t2\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"revenue\":5000000,\"profit\":1000000,\"ipRegistrationDuty\":{\"action\":\"registration\",\"filings\":1,\"stage\":\"withdrawn_before_registration\",\"withdrawalNoticeIssued\":true,\"beforeRegistrationDate\":true,\"withinThreeYears\":true}}}") []).map (fun c => (c.gross, c.credit, c.due))) == [(5000, 0, 5000)]

-- 3. Same withdrawn filing under purposive_333_30 reading -> full 5,000 RUB refund -> due = 0 RUB
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t3\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"revenue\":5000000,\"profit\":1000000,\"ipRegistrationDuty\":{\"action\":\"registration\",\"filings\":1,\"stage\":\"withdrawn_before_registration\",\"crossRefMode\":\"purposive_333_30\"}}}") []).map (fun c => (c.gross, c.credit, c.due))) == [(5000, 5000, 0)]

-- 4. Multi-filing withdrawal (3 filings): literal = 15,000 due, purposive = 0 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t4a\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"registration\",\"filings\":3,\"stage\":\"withdrawn_before_registration\"}}}") []).map (·.due)) == [15000]
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t4b\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"registration\",\"filings\":3,\"stage\":\"withdrawn_before_registration\",\"crossRefMode\":\"purposive_333_30\"}}}") []).map (·.due)) == [0]

-- 5. Pre-filing withdrawal (art. 333.40(1)(4)) and return without examination (art. 333.40(1)(7)): unaffected by typo -> due = 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t5a\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"registration\",\"stage\":\"withdrawn_pre_filing\"}}}") []).map (fun c => (c.gross, c.credit, c.due))) == [(5000, 5000, 0)]
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t5b\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"registration\",\"stage\":\"returned_unexamined\"}}}") []).map (fun c => (c.gross, c.credit, c.due))) == [(5000, 5000, 0)]

-- 6. Failed conditions under art. 333.40(1)(6) & (3) even in purposive mode: after registration date, no notice, or > 3 years -> 0 refund
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t6a\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"registration\",\"stage\":\"withdrawn_before_registration\",\"beforeRegistrationDate\":false,\"crossRefMode\":\"purposive_333_30\"}}}") []).map (·.due)) == [5000]
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t6b\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"registration\",\"stage\":\"withdrawn_before_registration\",\"withdrawalNoticeIssued\":false,\"crossRefMode\":\"purposive_333_30\"}}}") []).map (·.due)) == [5000]
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t6c\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"registration\",\"stage\":\"withdrawn_before_registration\",\"withinThreeYears\":false,\"crossRefMode\":\"purposive_333_30\"}}}") []).map (·.due)) == [5000]

-- 7. Schedule for items 2, 3, 4 under Art. 333.30 (2026):
--    item 2 (3 objects): 3 * 3,000 = 9,000 RUB; item 3 (3 objects): 5,000 + 2 * 3,000 = 11,000 RUB; item 4 (2 objects): 8,000 RUB
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dutyPerFiling .registerAmendment 3 == 9000
#guard dutyPerFiling .contractDisposal 3 == 11000
#guard dutyPerFiling .nonContractTransfer 2 == 8000

-- 8. Item 2 withdrawn_before_registration does not qualify under art. 333.40(1)(6) even in purposive mode -> 9,000 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t8\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"register_amendment\",\"objects\":3,\"stage\":\"withdrawn_before_registration\",\"crossRefMode\":\"purposive_333_30\"}}}") []).map (·.due)) == [9000]

-- 9. Overpayment refund (art. 333.40(1)(1)): paid 8,000 on 5,000 duty -> gross 8,000, credit 3,000, due 5,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t9\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"registration\",\"paidAmount\":8000}}}") []).map (fun c => (c.gross, c.credit, c.due))) == [(8000, 3000, 5000)]

-- 10. Exemptions (art. 333.35(1)(14)): RF citizen author-rightholder exempt on item 1 (0 due) but NOT on item 3 (5,000 due); company NOT exempt on item 1
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t10a\",\"country\":\"RU\",\"year\":2026,\"entity\":\"household\",\"household\":{\"year\":2026,\"adults\":[{\"age\":30,\"wages\":0}]},\"ipRegistrationDuty\":{\"action\":\"registration\",\"exemptAuthorCategory\":true}}") []).map (·.due)) == [0]
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t10b\",\"country\":\"RU\",\"year\":2026,\"entity\":\"household\",\"household\":{\"year\":2026,\"adults\":[{\"age\":30,\"wages\":0}]},\"ipRegistrationDuty\":{\"action\":\"contract_disposal\",\"exemptAuthorCategory\":true}}") []).map (·.due)) == [5000]
#guard ((family.run [] (gl "{\"schema\":\"global/2.0\",\"id\":\"t10c\",\"country\":\"RU\",\"year\":2026,\"entity\":\"company\",\"company\":{\"ipRegistrationDuty\":{\"action\":\"registration\",\"exemptAuthorCategory\":true}}}") []).map (·.due)) == [5000]

-- 11. Master equation theorem: due = gross - credit for every charge emitted
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem charges_wf (g : CanonGlobal) : ∀ c ∈ charges g, c.WF := by
  intro c hc
  simp only [charges, List.mem_map] at hc
  rcases hc with ⟨⟨item, idx⟩, _, rfl⟩
  simp only [Charge.WF, evaluateFiling]

end RuGlobal.Y2026.Req91IpDutyRefund
