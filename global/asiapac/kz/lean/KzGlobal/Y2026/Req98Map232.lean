import KzGlobal.Y2026.Subsoil

/-!
# Kazakhstan 2026: Treaty Mutual Agreement Procedure (MAP) Intake Refusal Rule (Tax Code 2025 No. 214-VIII art. 232)

Model fix for job `mfx98` (Tax year 2026 only: wired into
`KzGlobal.Y2026.plan` (`KzGlobal/Y2026/Model.lean`); the 2025 model is unchanged.

## Official Statutory Sources (Eight Checks)
1. **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII** (in force 2026-01-01),
   official Russian text (Adilet — Information and Legal System of Regulatory Legal Acts of the Republic of Kazakhstan):
   - URL: `https://old.adilet.zan.kz/rus/docs/K2500000214`
   - Live fetched text date: `2026-12-04T16:25Z`, SHA-256: `e2cfb1af0167cfc5f64bf495c8b7e05184941a31b75b6c1f61e3aa27ef92e161`
   - Held official copy: `global/y2026/workB/fetch/kz/tc2025.html.txt`
   - Held copy SHA-256: `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`
2. **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII** (in force 2026-01-01),
   official Kazakh text (Adilet):
   - URL: `https://old.adilet.zan.kz/kaz/docs/K2500000214`
   - Live fetched text date: `2026-12-04T16:25Z`, SHA-256: `4f900f295a2694cc8fb1eb1733deb2d9076a76eb1c8dc62dc8c49094f59f6b5e`
3. **Predecessor Tax Code of the Republic of Kazakhstan of 25 December 2017 No. 120-VI** (art. 221, as amended by Law No. 382-VI of 10 December 2020; repealed upon entry into force of Tax Code 2025 on 1 January 2026), held official copy:
   - Held file: `exchange/law/KZ/tc_wb20250611.txt`
   - Structural provenance: former art. 221 points 2, 3, and 4 were consolidated into art. 232 point 2 of Tax Code 2025; former point 5 (request for additional documents) became art. 232 point 3; former point 6(2) (5-working-day intake refusal for missing mandatory attachments) became art. 232 point 4(2) while retaining the cross-reference to point 3.

## Year in Force and Territorial Scope
- **Year in force**: **2026** (Tax Code 2025 No. 214-VIII effective 1 January 2026).
- **Sub-national level**: Central (republican) level only — Competent Authority of the Republic of Kazakhstan (Ministry of Finance / State Revenue Committee); no oblast, city, or municipal variation.
- **Statutory filing fee**: `0` KZT (no state duty is imposed for a MAP application under art. 232 or Chapter 72 art. 661–668).

## Verbatim Statutory Provisions (Tax Code 2025 No. 214-VIII, in force 2026-01-01)
- **Art. 232(1)** (Scope of MAP application):
  RU: «1. Лицо вправе обратиться в уполномоченный орган с заявлением о проведении процедуры взаимного согласования с компетентным органом иностранного государства, с которым Республикой Казахстан заключен международный договор, в целях: 1) применения положений международного договора; 2) определения статуса резидентства.»
- **Art. 232(2)** (Mandatory initial documents):
  RU: For subpoint 1 (`treaty_application`), accounting documents confirming receipt/accrual of income and/or withholding/payment of taxes, plus notarised copies of: `(1)` contracts; `(2)` legal persons — constituent documents and/or trade register extract and documents confirming place of effective management in Kazakhstan; natural persons — Kazakhstan ID/passport, foreign passport or stateless ID, residence permit (if any), and stay-period documents; `(3)` final court decision (if any). For subpoint 2 (`residency`), only subpoints `(2)` and `(3)` of part 2 of point 2 are required (accounting documents and contracts are not required).
- **Art. 232(3)** (Competent authority right to request additional documents):
  RU: «3. Уполномоченный орган вправе требовать у лица представления дополнительных документов, необходимых для проведения процедуры взаимного согласования.»
  KK: «3. Уәкілетті орган тұлғадан өзара келісу рәсімін жүргізу үшін қажетті қосымша құжаттарды ұсынуды талап етуге құқылы.»
- **Art. 232(4)** (5-working-day intake refusal rule — enacted cross-reference to point 3):
  RU: «4. Уполномоченный орган в течение пяти рабочих дней со дня подачи заявления направляет решение об отказе в принятии заявления в случаях:
  1) отсутствия между Республикой Казахстан и иностранным государством международного договора;
  2) непредставления документов, предусмотренных пунктом 3 настоящей статьи.
  При отказе в принятии заявления по основанию, предусмотренному подпунктом 2) части первой настоящего пункта, лицо вправе повторно подать заявление после устранения выявленных нарушений.»
  KK: «4. Уәкілетті орган өтініш берілген күннен бастап бес жұмыс күні ішінде:
  1) Қазақстан Республикасы мен шет мемлекет арасында халықаралық шарт болмаған;
  2) осы баптың 3-тармағында көзделген құжаттар ұсынылмаған жағдайда өтінішті қабылдаудан бас тарту туралы шешім жібереді.»
  (Drafting cross-reference mismatch in both RU and KK enacted texts: subpoint 2 cites `пунктом 3` / `3-тармағында` — additional documents requested by the competent authority — instead of `пунктом 2` — mandatory initial documents.)
- **Art. 232(5)** (45-calendar-day review period):
  RU: «5. Уполномоченный орган рассматривает заявление в течение сорока пяти календарных дней со дня его получения, за исключением случаев, предусмотренных пунктом 4 настоящей статьи.»
- **Art. 232(6)–(7)** (Decision to conduct or refuse MAP; 2-working-day notice):
  RU: Refusal to conduct MAP is sent within «двух рабочих дней» (2 working days) on three grounds:
  `(1)` grounds in the application do not conform to the international treaty (explicitly inapplicable to residency status applications under art. 232(1)(2));
  `(2)` false/unreliable information provided;
  `(3)` failure during review to provide additional documents requested under point 3.
- **Art. 232(8)–(11)** (Conduct, termination, 7-working-day final notice, binding effect):
  RU: Termination grounds under art. 232(9): `(1)` applicant withdrawal; `(2)` false/unreliable information; `(3)` failure during MAP to provide additional documents requested under point 3. Final outcome notice sent within «семи рабочих дней» (7 working days, art. 232(10)). Decision is binding on tax authorities (art. 232(11)).
- **Related cross-references in Tax Code 2025**:
  - **Art. 65(8)(4)**: Statute of limitations (`срок исковой давности`, art. 65(2)) is extended until execution of the decision adopted under art. 232 MAP.
  - **Art. 700(5)**: Refund of withholding tax via liquidated/bankrupt tax agent may be referred to art. 232 MAP if the foreign competent authority refuses in writing or fails to reply for more than 2 years.
  - **Art. 702(2)**: Special authentication procedure for non-resident residency certificates may be agreed via art. 232 MAP.

## Statutory Conditions Checklist (Eight Checks #4)
| Provision & condition | Status |
|---|---|
| Art. 232(1)(1)/(2): MAP purpose (`treaty_application` vs `residency`) | input flag (`purpose`) |
| Art. 232(2): legal person vs natural person mandatory attachments | modelled + input flags (`applicantType`, `hasPoint2Docs` or granular flags) |
| Art. 232(2): notarisation / translation / apostille formality of copies | not modelled (assumed satisfied when document flags are true) |
| Art. 232(3): competent authority request for additional documents | input flag (`point3DocsRequested`, `hasPoint3Docs`) |
| Art. 232(4)(1): existence of tax treaty between KZ and foreign state | input flag (`treatyInForce`, default `true`) |
| Art. 232(4)(2): 5-working-day intake refusal & point 3 vs point 2 cross-reference | modelled (`crossRefMode`: `"literal_pt3"` default vs `"purposive_pt2"`) |
| Art. 232(4) pt. 2: right to refile after curing art. 232(4)(2) refusal | modelled (reported in outcome / statute / unsupported notes) |
| Art. 232(5): 45-calendar-day review period | modelled (recorded in decision metadata) |
| Art. 232(7)(1): non-conformity with treaty (inapplicable to `residency`) | modelled + input flag (`groundsConformTreaty`) |
| Art. 232(7)(2) & 232(9)(2): false/unreliable information | input flag (`falseInfo`) |
| Art. 232(7)(3) & 232(9)(3): failure to submit point 3 additional docs in review/conduct | modelled + input flags (`point3DocsRequested`, `hasPoint3Docs`, `point3DocsFailedInConduct`) |
| Art. 232(9)(1): applicant withdrawal during MAP | input flag (`applicantWithdrew`) |
| Art. 232(10)–(11): 7-working-day notice & binding treaty relief | modelled (`agreedReliefAmount` granted iff MAP succeeds) |
| Art. 65(8)(4): statute of limitations extension until MAP execution | modelled (recorded in decision metadata when MAP is accepted/conducted) |
| Treaty-specific substantive allocation / foreign CA negotiation | not modelled (modelled via `disputedTax` and `agreedReliefAmount` inputs) |

## Input Schema (Optional — inactive unless trigger key is present)
Looked up on `company`, `household`, or top-level JSON:
- Trigger keys:
  - `map232` (JSON object), or alias `treatyMap` or `mapApplication`, or
  - `mapApplications` (JSON array of objects for multiple MAP applications).
- Fields inside each MAP application object:
  - `id` : String (optional label for event identification)
  - `purpose` : `"treaty_application"` (default, art. 232(1)(1)) | `"residency"` (art. 232(1)(2))
  - `applicantType` : `"legal_entity"` (default for `entity == "company"`) | `"individual"` (default for `entity == "household"`)
  - `treatyInForce` : Bool (default `true`; `false` triggers art. 232(4)(1) refusal)
  - `hasPoint2Docs` : Bool (optional override; if omitted, computed from the granular art. 232(2) flags below)
  - `hasAccountingDocs` : Bool (default `true`; required for `treaty_application` only)
  - `hasContracts` : Bool (default `true`; required for `treaty_application` only)
  - `hasConstituentDocs` : Bool (default `true`; required for `legal_entity`)
  - `hasPoemDocs` : Bool (default `true`; required for `legal_entity`)
  - `hasIdentityDocs` : Bool (default `true`; required for `individual`)
  - `hasStayDocs` : Bool (default `true`; required for `individual`)
  - `courtDecisionExists` : Bool (default `false`; if `true`, `hasCourtDecision` is required)
  - `hasCourtDecision` : Bool (default `true`; checked only when `courtDecisionExists = true`)
  - `point3DocsRequested` : Bool (default `false`, or `true` if `hasPoint3Docs` is explicitly set to `false`)
  - `hasPoint3Docs` : Bool (default `false` when `point3DocsRequested = true`, else `true`)
  - `stage` : `"full"` (default: intake -> 45-day review -> conduct) | `"intake"` (5-working-day intake check only) | `"review"` (intake + 45-day review) | `"conduct"` (alias for `"full"`)
  - `crossRefMode` (alias `intakeRuleMode`) : `"literal_pt3"` (default: enacted TC 2025 art. 232(4)(2) citing point 3) | `"purposive_pt2"` (intended art. 232(2) mandatory documents check, matching TC 2017 art. 221(6)(2))
  - `groundsConformTreaty` : Bool (default `true`; art. 232(7)(1), inapplicable when `purpose == "residency"`)
  - `falseInfo` : Bool (default `false`; art. 232(7)(2) / art. 232(9)(2))
  - `applicantWithdrew` : Bool (default `false`; art. 232(9)(1))
  - `point3DocsFailedInConduct` : Bool (default `false`; art. 232(9)(3))
  - `disputedTax` (aliases `treatyReliefAmount`, `whtDisputed`) : Int KZT (default `0`)
  - `agreedReliefAmount` : Int KZT (optional; defaults to `disputedTax`, clamped to `[0, disputedTax]`)
  - `alreadyInKzTax` : Bool (default `false`; if `false`, `gross = disputedTax`, `credit = grantedRelief`, `due = disputedTax - grantedRelief`; if `true`, `gross = 0`, `credit = grantedRelief`, `refundable = true`, `due = -grantedRelief`)
  - `oecd` : `"6000"` (default `.other`) | `"1200"` (`.cit`) | `"1100"` (`.pit`) | `"1300"` (`.incomeOther`)
-/

namespace KzGlobal.Y2026.Req98Map232
open TaxKernel TaxKernel.Global

/-- Statutory filing fee for a MAP application under Tax Code 2025 art. 232 (0 KZT). -/
def filingFeeKzt : Int := 0

/-- Intake refusal notice deadline in working days (Tax Code 2025 art. 232(4)). -/
def intakeNoticeWorkingDays : Nat := 5

/-- Application review period in calendar days (Tax Code 2025 art. 232(5)). -/
def reviewPeriodCalendarDays : Nat := 45

/-- Refusal to conduct MAP notice deadline in working days (Tax Code 2025 art. 232(7)). -/
def reviewRefusalWorkingDays : Nat := 2

/-- Final MAP outcome notice deadline in working days (Tax Code 2025 art. 232(10)). -/
def finalOutcomeWorkingDays : Nat := 7

inductive MapPurpose where
  | treatyApplication
  | residency
  deriving Repr, DecidableEq, BEq, Inhabited

inductive ApplicantKind where
  | legalEntity
  | individual
  deriving Repr, DecidableEq, BEq, Inhabited

inductive MapStage where
  | intake
  | review
  | full
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Evaluation mode for the art. 232(4)(2) cross-reference:
    - `literalPt3`: enacted Tax Code 2025 art. 232(4)(2) text citing point 3 additional documents;
    - `purposivePt2`: predecessor/intended reference to point 2 mandatory initial documents. -/
inductive CrossRefMode where
  | literalPt3
  | purposivePt2
  deriving Repr, DecidableEq, BEq, Inhabited

inductive MapOutcome where
  | refusedIntakeNoTreaty
  | refusedIntakeMissingPt3
  | refusedIntakeMissingPt2
  | intakeAccepted
  | refusedConductNonConform
  | refusedConductFalseInfo
  | refusedConductMissingPt3
  | reviewAccepted
  | terminatedWithdrawal
  | terminatedFalseInfo
  | terminatedMissingPt3
  | grantedBinding
  deriving Repr, DecidableEq, BEq, Inhabited

structure MapInput where
  /-- the application's id (input identifier, printed only; L057 D5: was a String tested for emptiness) -/
  appId : Option TaxKernel.Global.RecordId := none
  purpose : MapPurpose := .treatyApplication
  applicantType : ApplicantKind := .legalEntity
  treatyInForce : Bool := true
  hasPoint2DocsOverride : Option Bool := none
  hasAccountingDocs : Bool := true
  hasContracts : Bool := true
  hasConstituentDocs : Bool := true
  hasPoemDocs : Bool := true
  hasIdentityDocs : Bool := true
  hasStayDocs : Bool := true
  courtDecisionExists : Bool := false
  hasCourtDecision : Bool := true
  point3DocsRequested : Bool := false
  hasPoint3Docs : Bool := true
  stage : MapStage := .full
  crossRefMode : CrossRefMode := .literalPt3
  groundsConformTreaty : Bool := true
  falseInfo : Bool := false
  applicantWithdrew : Bool := false
  point3DocsFailedInConduct : Bool := false
  disputedTax : Int := 0
  agreedReliefOverride : Option Int := none
  alreadyInKzTax : Bool := false
  oecd : Oecd := .other
  deriving Repr, Inhabited

structure MapDecision where
  outcome : MapOutcome
  acceptedAtIntake : Bool
  refileRight : Bool
  noticeWorkingDays : Nat
  reviewCalendarDays : Nat
  limitationExtendedArt65 : Bool
  point2DocsComplete : Bool
  point3DocsMissing : Bool
  crossRefDiverges : Bool
  grantedRelief : Int
  statuteCite : String
  eventLabel : String
  deriving Repr, Inhabited

private def nonNeg (x : Int) : Int := if x > 0 then x else 0

/-- Check mandatory initial documents under Tax Code 2025 art. 232(2).
    For `residency` (art. 232(1)(2)), accounting documents and contracts are not required;
    only subpoints (2) and (3) of part 2 of art. 232(2) apply. -/
def checkPoint2Docs (inp : MapInput) : Bool :=
  match inp.hasPoint2DocsOverride with
  | some b => b
  | none =>
    let incomeAndContractsOk :=
      match inp.purpose with
      | .treatyApplication => inp.hasAccountingDocs && inp.hasContracts
      | .residency => true
    let identityOrStatusOk :=
      match inp.applicantType with
      | .legalEntity => inp.hasConstituentDocs && inp.hasPoemDocs
      | .individual => inp.hasIdentityDocs && inp.hasStayDocs
    let courtOk := !inp.courtDecisionExists || inp.hasCourtDecision
    incomeAndContractsOk && identityOrStatusOk && courtOk

/-- Whether additional documents requested by the competent authority under art. 232(3) are missing. -/
def checkPoint3Missing (inp : MapInput) : Bool :=
  inp.point3DocsRequested && !inp.hasPoint3Docs

/-- Intake-stage check under Tax Code 2025 art. 232(4) (5 working days).
    Returns `some refusalOutcome` if refused at intake, or `none` if accepted at intake. -/
def evalIntakeRefusal (mode : CrossRefMode) (treatyInForce pt2Complete pt3Missing : Bool) : Option MapOutcome :=
  if !treatyInForce then
    some .refusedIntakeNoTreaty
  else
    match mode with
    | .literalPt3 =>
      if pt3Missing then some .refusedIntakeMissingPt3 else none
    | .purposivePt2 =>
      if !pt2Complete then some .refusedIntakeMissingPt2 else none

/-- Effective agreed treaty relief clamped to `[0, max(0, disputedTax)]`. -/
def effectiveAgreedRelief (inp : MapInput) : Int :=
  let disp := nonNeg inp.disputedTax
  match inp.agreedReliefOverride with
  | none => disp
  | some r => min (nonNeg r) disp

def MapOutcome.isGranted : MapOutcome → Bool
  | .intakeAccepted | .reviewAccepted | .grantedBinding => true
  | _ => false

def MapOutcome.code : MapOutcome → String
  | .refusedIntakeNoTreaty => "refused_intake_no_treaty"
  | .refusedIntakeMissingPt3 => "refused_intake_missing_pt3"
  | .refusedIntakeMissingPt2 => "refused_intake_missing_pt2"
  | .intakeAccepted => "intake_accepted"
  | .refusedConductNonConform => "refused_conduct_non_conform"
  | .refusedConductFalseInfo => "refused_conduct_false_info"
  | .refusedConductMissingPt3 => "refused_conduct_missing_pt3"
  | .reviewAccepted => "review_accepted"
  | .terminatedWithdrawal => "terminated_withdrawal"
  | .terminatedFalseInfo => "terminated_false_info"
  | .terminatedMissingPt3 => "terminated_missing_pt3"
  | .grantedBinding => "granted_binding"

def CrossRefMode.code : CrossRefMode → String
  | .literalPt3 => "literal_pt3"
  | .purposivePt2 => "purposive_pt2"

def MapPurpose.code : MapPurpose → String
  | .treatyApplication => "treaty_application"
  | .residency => "residency"

/-- Evaluate a MAP application across intake (art. 232(4)), 45-day review (art. 232(5)–(7)),
    and conduct/decision (art. 232(8)–(11)). -/
def evaluateMap (inp : MapInput) : MapDecision :=
  let pt2Complete := checkPoint2Docs inp
  let pt3Missing := checkPoint3Missing inp
  let litRefusal := evalIntakeRefusal .literalPt3 inp.treatyInForce pt2Complete pt3Missing
  let purpRefusal := evalIntakeRefusal .purposivePt2 inp.treatyInForce pt2Complete pt3Missing
  let diverges := litRefusal.isNone != purpRefusal.isNone
  let intakeRefusal :=
    match inp.crossRefMode with
    | .literalPt3 => litRefusal
    | .purposivePt2 => purpRefusal
  let outcome : MapOutcome :=
    match intakeRefusal with
    | some ref => ref
    | none =>
      match inp.stage with
      | .intake => .intakeAccepted
      | .review | .full =>
        -- Art. 232(7) substantive review grounds (2 working days notice)
        if inp.purpose == .treatyApplication && !inp.groundsConformTreaty then
          .refusedConductNonConform
        else if inp.falseInfo then
          .refusedConductFalseInfo
        else if pt3Missing then
          .refusedConductMissingPt3
        else
          match inp.stage with
          | .review => .reviewAccepted
          | _ =>
            -- Art. 232(9) termination grounds during MAP conduct
            if inp.applicantWithdrew then
              .terminatedWithdrawal
            else if inp.falseInfo then
              .terminatedFalseInfo
            else if inp.point3DocsFailedInConduct then
              .terminatedMissingPt3
            else
              .grantedBinding
  let acceptedAtIntake := intakeRefusal.isNone
  let refileRight :=
    outcome == .refusedIntakeMissingPt3 || outcome == .refusedIntakeMissingPt2
  let noticeDays :=
    match outcome with
    | .refusedIntakeNoTreaty | .refusedIntakeMissingPt3 | .refusedIntakeMissingPt2 =>
      intakeNoticeWorkingDays
    | .refusedConductNonConform | .refusedConductFalseInfo | .refusedConductMissingPt3 =>
      reviewRefusalWorkingDays
    | .grantedBinding => finalOutcomeWorkingDays
    | _ => 0
  let reviewDays := if acceptedAtIntake then reviewPeriodCalendarDays else 0
  let limExt :=
    match outcome with
    | .reviewAccepted | .grantedBinding => true
    | _ => false
  let granted := if outcome.isGranted then effectiveAgreedRelief inp else 0
  let idPrefix := match inp.appId with | none => "" | some a => s!"{a}: "
  let eventLabel :=
    s!"{idPrefix}MAP art. 232 ({inp.purpose.code}, {inp.crossRefMode.code}): {outcome.code}"
  let divergeNote :=
    if diverges then
      match inp.crossRefMode with
      | .literalPt3 =>
        if !pt2Complete && !pt3Missing then
          "; art. 232(4)(2) cites point 3 rather than point 2 (missing point 2 documents do not trigger intake refusal under enacted text)"
        else
          "; art. 232(4)(2) cites point 3 rather than point 2 (missing point 3 documents trigger 5-working-day intake refusal with refile right under enacted text)"
      | .purposivePt2 =>
        if !pt2Complete && !pt3Missing then
          "; purposive reading applying art. 232(4)(2) to art. 232(2) mandatory documents (differs from enacted literal point 3 text)"
        else
          "; purposive reading routes missing point 3 documents past intake to art. 232(7)(3) review (differs from enacted literal point 3 text)"
    else ""
  let baseStatute :=
    match outcome with
    | .refusedIntakeNoTreaty =>
      s!"Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 4 подп. 1): отказ в принятии заявления в течение {intakeNoticeWorkingDays} рабочих дней (отсутствие международного договора; повторная подача по ч. 2 п. 4 не применяется)"
    | .refusedIntakeMissingPt3 =>
      s!"Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 4 подп. 2) (дословно: п. 3), ч. 2 п. 4: отказ в принятии заявления в течение {intakeNoticeWorkingDays} рабочих дней за непредставление документов п. 3; право на повторную подачу после устранения нарушений"
    | .refusedIntakeMissingPt2 =>
      s!"Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 4 подп. 2) (телеологически к п. 2), ч. 2 п. 4: отказ в принятии заявления в течение {intakeNoticeWorkingDays} рабочих дней за непредставление документов п. 2; право на повторную подачу после устранения нарушений"
    | .intakeAccepted =>
      s!"Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 4–5: заявление принято к рассмотрению (срок рассмотрения {reviewPeriodCalendarDays} календарных дней; сбор 0 тенге)"
    | .refusedConductNonConform =>
      s!"Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 5, п. 7 подп. 1): отказ в проведении ПВС в течение {reviewRefusalWorkingDays} рабочих дней (основания не соответствуют международному договору)"
    | .refusedConductFalseInfo =>
      s!"Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 5, п. 7 подп. 2): отказ в проведении ПВС в течение {reviewRefusalWorkingDays} рабочих дней (представлены недостоверные сведения)"
    | .refusedConductMissingPt3 =>
      s!"Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 3, п. 5, п. 7 подп. 3): отказ в проведении ПВС в течение {reviewRefusalWorkingDays} рабочих дней (непредставление дополнительных документов по п. 3)"
    | .reviewAccepted =>
      s!"Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 5–6, ст. 65 п. 8 подп. 4): решение о проведении ПВС принято (срок исковой давности продлевается до исполнения решения ПВС)"
    | .terminatedWithdrawal =>
      "Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 9 подп. 1): прекращение ПВС вследствие отзыва заявления"
    | .terminatedFalseInfo =>
      "Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 9 подп. 2): прекращение ПВС вследствие выявления недостоверных сведений"
    | .terminatedMissingPt3 =>
      "Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 3, п. 9 подп. 3): прекращение ПВС вследствие непредставления дополнительных документов по п. 3"
    | .grantedBinding =>
      s!"Налоговый кодекс 2025 (№ 214-VIII) ст. 232 п. 1, 6, 8, 10–11, ст. 65 п. 8 подп. 4): решение по ПВС принято и обязательно для налоговых органов (уведомление в течение {finalOutcomeWorkingDays} рабочих дней; срок исковой давности продлен до исполнения решения; сбор 0 тенге)"
  { outcome
  , acceptedAtIntake
  , refileRight
  , noticeWorkingDays := noticeDays
  , reviewCalendarDays := reviewDays
  , limitationExtendedArt65 := limExt
  , point2DocsComplete := pt2Complete
  , point3DocsMissing := pt3Missing
  , crossRefDiverges := diverges
  , grantedRelief := granted
  , statuteCite := baseStatute ++ divergeNote
  , eventLabel
  }

def mapTaxName : String :=
  "Процедура взаимного согласования по международному договору (ст. 232 НК РК 2025)"

/-- Build a kernel `Charge` satisfying `Charge.WF` (`due = gross - credit`). -/
def makeCharge (inp : MapInput) (dec : MapDecision) : Charge :=
  let disp := nonNeg inp.disputedTax
  if inp.alreadyInKzTax then
    charge inp.oecd mapTaxName disp id (fun _ => 0)
      (credit := dec.grantedRelief)
      (refundable := true)
      (event := dec.eventLabel)
      (level := .central)
      (bearer := .entity)
      (statute := dec.statuteCite)
  else
    charge inp.oecd mapTaxName disp id id
      (credit := dec.grantedRelief)
      (refundable := false)
      (event := dec.eventLabel)
      (level := .central)
      (bearer := .entity)
      (statute := dec.statuteCite)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem makeCharge_wf (inp : MapInput) (dec : MapDecision) :
    (makeCharge inp dec).WF := by
  unfold makeCharge
  split <;> exact charge_wf ..

/-! ## JSON Parsing Helpers -/

private def objVal? (j : Lean.Json) (k : String) : Option Lean.Json :=
  match j.getObjVal? k with
  | .ok v => some v
  | .error _ => none

private def lookupRootVal? (g : CanonGlobal) (k : String) : Option Lean.Json :=
  match objVal? (Subsoil.cj g) k with
  | some v => some v
  | none =>
    match objVal? g.household.raw k with
    | some v => some v
    | none => objVal? g.raw k

private def jsonToInt? (j : Lean.Json) : Option Int :=
  match j.getInt? with
  | .ok n => some n
  | .error _ =>
    match j.getNum? with
    | .ok n => some (divR .halfUp n.mantissa (10 ^ n.exponent))
    | .error _ => none

private def jBool? (j : Lean.Json) (k : String) : Option Bool :=
  (objVal? j k).bind fun v =>
    match v.getBool? with
    | .ok b => some b
    | .error _ => none

private def jBool (j : Lean.Json) (k : String) (d : Bool) : Bool :=
  (jBool? j k).getD d

private def jStr (j : Lean.Json) (k : String) (d : String := "") : String :=
  match objVal? j k with
  | some v =>
    match v.getStr? with
    | .ok s => s
    | .error _ => d
  | none => d

private def jInt? (j : Lean.Json) (k : String) : Option Int :=
  (objVal? j k).bind jsonToInt?

private def parsePurpose (s : String) : MapPurpose :=
  match s with
  | "residency" | "residency_status" | "dual_residency" | "2" => .residency
  | _ => .treatyApplication

private def parseApplicant (g : CanonGlobal) (s : String) : ApplicantKind :=
  match s with
  | "individual" | "natural_person" | "person" => .individual
  | "legal_entity" | "company" | "entity" => .legalEntity
  | _ => if g.entity == .household then .individual else .legalEntity

private def parseStage (s : String) : MapStage :=
  match s with
  | "intake" => .intake
  | "review" => .review
  | _ => .full

private def parseCrossRefMode (s : String) : CrossRefMode :=
  match s with
  | "purposive_pt2" | "purposive" | "point2" | "pt2" => .purposivePt2
  | _ => .literalPt3

private def parseOecd (s : String) : Oecd :=
  match s with
  | "1100" | "pit" => .pit
  | "1200" | "cit" => .cit
  | "1300" | "incomeOther" | "wht" => .incomeOther
  | _ => .other

private def parseMapInput (g : CanonGlobal) (j : Lean.Json) : MapInput :=
  let pt3ReqOpt := jBool? j "point3DocsRequested"
  let hasPt3Opt := jBool? j "hasPoint3Docs"
  -- If hasPoint3Docs is explicitly false and point3DocsRequested is omitted, treat pt. 3 docs as requested.
  let pt3Req :=
    match pt3ReqOpt with
    | some b => b
    | none => hasPt3Opt == some false
  let hasPt3 :=
    match hasPt3Opt with
    | some b => b
    | none => !pt3Req
  let disp :=
    (jInt? j "disputedTax").orElse (fun _ => jInt? j "treatyReliefAmount")
      |>.orElse (fun _ => jInt? j "whtDisputed")
      |>.getD 0
  let modeStr :=
    let s1 := jStr j "crossRefMode" ""
    if s1.isEmpty then jStr j "intakeRuleMode" "literal_pt3" else s1
  { appId := let s := jStr j "id" ""; if s.isEmpty then none else some ⟨s⟩
  , purpose := parsePurpose (jStr j "purpose" "treaty_application")
  , applicantType := parseApplicant g (jStr j "applicantType" "")
  , treatyInForce := jBool j "treatyInForce" true
  , hasPoint2DocsOverride := jBool? j "hasPoint2Docs"
  , hasAccountingDocs := jBool j "hasAccountingDocs" true
  , hasContracts := jBool j "hasContracts" true
  , hasConstituentDocs := jBool j "hasConstituentDocs" true
  , hasPoemDocs := jBool j "hasPoemDocs" true
  , hasIdentityDocs := jBool j "hasIdentityDocs" true
  , hasStayDocs := jBool j "hasStayDocs" true
  , courtDecisionExists := jBool j "courtDecisionExists" false
  , hasCourtDecision := jBool j "hasCourtDecision" true
  , point3DocsRequested := pt3Req
  , hasPoint3Docs := hasPt3
  , stage := parseStage (jStr j "stage" "full")
  , crossRefMode := parseCrossRefMode modeStr
  , groundsConformTreaty := jBool j "groundsConformTreaty" true
  , falseInfo := jBool j "falseInfo" false
  , applicantWithdrew := jBool j "applicantWithdrew" false
  , point3DocsFailedInConduct := jBool j "point3DocsFailedInConduct" false
  , disputedTax := disp
  , agreedReliefOverride := jInt? j "agreedReliefAmount"
  , alreadyInKzTax := jBool j "alreadyInKzTax" false
  , oecd := parseOecd (jStr j "oecd" "6000")
  }

/-- Read all MAP application inputs from `company`, `household`, or top-level JSON.
    Returns `[]` unless one of `mapApplications`, `map232`, `treatyMap`, `mapApplication` is present. -/
def readMapInputs (g : CanonGlobal) : List MapInput :=
  let fromArr : List Lean.Json :=
    match lookupRootVal? g "mapApplications" with
    | some j =>
      match j.getArr? with
      | .ok a => a.toList
      | .error _ => []
    | none => []
  let single? : Option Lean.Json :=
    (lookupRootVal? g "map232").orElse (fun _ => lookupRootVal? g "treatyMap")
      |>.orElse (fun _ => lookupRootVal? g "mapApplication")
  let objs : List Lean.Json :=
    match single? with
    | some j =>
      match j.getObj? with
      | .ok _ => j :: fromArr
      | .error _ => fromArr
    | none => fromArr
  objs.map (parseMapInput g)

def mapCharges (g : CanonGlobal) : List Charge :=
  (readMapInputs g).map fun inp => makeCharge inp (evaluateMap inp)

def family : Family :=
  { name := "6000 процедура взаимного согласования (2026: ст. 232 НК РК 2025, прием заявления п. 4 подп. 2))"
  , covers := []
  , run := fun _ g _ => mapCharges g
  }

def unsupported (g : CanonGlobal) : List String :=
  let inputs := readMapInputs g
  if inputs.isEmpty then []
  else
    inputs.foldl (fun acc inp =>
      let dec := evaluateMap inp
      let tag := match inp.appId with | none => "" | some a => s!" [{a}]"
      let divergeMsg :=
        if dec.crossRefDiverges then
          [s!"ст. 232 п. 4 подп. 2) НК РК 2025{tag}: enacted RU/KK text cites point 3 additional documents rather than point 2 mandatory initial documents; intake decision diverges between literal_pt3 and purposive_pt2 modes (outcome: {dec.outcome.code})"]
        else []
      let refileMsg :=
        if dec.refileRight then
          [s!"ст. 232 п. 4 ч. 2 НК РК 2025{tag}: applicant may refile after curing the art. 232(4)(2) document omission (5-working-day refusal notice)"]
        else []
      let limMsg :=
        if dec.limitationExtendedArt65 then
          [s!"ст. 65 п. 8 подп. 4) НК РК 2025{tag}: statute of limitations extended until execution of the art. 232 MAP decision"]
        else []
      acc ++ divergeMsg ++ refileMsg ++ limMsg) []

/-! ## Checks (hand figures from Tax Code 2025 No. 214-VIII art. 232, art. 65(8)(4)) -/

-- 1. Enacted literal_pt3: missing point 2 initial docs is NOT refused at intake under art. 232(4)(2)
private def exMissingPt2Literal : MapInput :=
  { hasPoint2DocsOverride := some false, disputedTax := 5000000, stage := .intake, crossRefMode := .literalPt3 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluateMap exMissingPt2Literal).outcome == .intakeAccepted
#guard (evaluateMap exMissingPt2Literal).acceptedAtIntake == true
#guard (evaluateMap exMissingPt2Literal).crossRefDiverges == true
#guard (evaluateMap exMissingPt2Literal).grantedRelief == 5000000
#guard (makeCharge exMissingPt2Literal (evaluateMap exMissingPt2Literal)).due == 0

-- 2. Purposive_pt2: same missing point 2 initial docs IS refused at intake (5 working days, refile = true)
private def exMissingPt2Purposive : MapInput :=
  { exMissingPt2Literal with crossRefMode := .purposivePt2 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluateMap exMissingPt2Purposive).outcome == .refusedIntakeMissingPt2
#guard (evaluateMap exMissingPt2Purposive).acceptedAtIntake == false
#guard (evaluateMap exMissingPt2Purposive).refileRight == true
#guard (evaluateMap exMissingPt2Purposive).noticeWorkingDays == 5
#guard (evaluateMap exMissingPt2Purposive).crossRefDiverges == true
#guard (evaluateMap exMissingPt2Purposive).grantedRelief == 0
#guard (makeCharge exMissingPt2Purposive (evaluateMap exMissingPt2Purposive)).due == 5000000

-- 3. Enacted literal_pt3: missing point 3 additional docs at intake triggers 5-working-day refusal with refile right
private def exMissingPt3Literal : MapInput :=
  { point3DocsRequested := true, hasPoint3Docs := false, disputedTax := 5000000, stage := .intake, crossRefMode := .literalPt3 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluateMap exMissingPt3Literal).outcome == .refusedIntakeMissingPt3
#guard (evaluateMap exMissingPt3Literal).acceptedAtIntake == false
#guard (evaluateMap exMissingPt3Literal).refileRight == true
#guard (evaluateMap exMissingPt3Literal).noticeWorkingDays == 5
#guard (evaluateMap exMissingPt3Literal).crossRefDiverges == true
#guard (makeCharge exMissingPt3Literal (evaluateMap exMissingPt3Literal)).due == 5000000

-- 4. Purposive_pt2: missing point 3 additional docs passes intake and is refused in 45-day review under art. 232(7)(3) (2 working days, no art. 232(4) pt. 2 refile)
private def exMissingPt3PurposiveIntake : MapInput :=
  { exMissingPt3Literal with crossRefMode := .purposivePt2, stage := .intake }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluateMap exMissingPt3PurposiveIntake).outcome == .intakeAccepted
#guard (evaluateMap exMissingPt3PurposiveIntake).crossRefDiverges == true

private def exMissingPt3PurposiveFull : MapInput :=
  { exMissingPt3Literal with crossRefMode := .purposivePt2, stage := .full }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluateMap exMissingPt3PurposiveFull).outcome == .refusedConductMissingPt3
#guard (evaluateMap exMissingPt3PurposiveFull).acceptedAtIntake == true
#guard (evaluateMap exMissingPt3PurposiveFull).refileRight == false
#guard (evaluateMap exMissingPt3PurposiveFull).noticeWorkingDays == 2
#guard (evaluateMap exMissingPt3PurposiveFull).reviewCalendarDays == 45
#guard (makeCharge exMissingPt3PurposiveFull (evaluateMap exMissingPt3PurposiveFull)).due == 5000000

-- 5. Art. 232(4)(1): no tax treaty with foreign state -> intake refusal in both modes, no refile right
private def exNoTreaty : MapInput :=
  { treatyInForce := false, disputedTax := 3000000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluateMap exNoTreaty).outcome == .refusedIntakeNoTreaty
#guard (evaluateMap exNoTreaty).refileRight == false
#guard (evaluateMap exNoTreaty).noticeWorkingDays == 5
#guard (evaluateMap exNoTreaty).crossRefDiverges == false
#guard (makeCharge exNoTreaty (evaluateMap exNoTreaty)).due == 3000000

-- 6. Granular art. 232(2) docs: residency application does NOT require accounting docs or contracts
private def exResidencyNoContracts : MapInput :=
  { purpose := .residency, hasAccountingDocs := false, hasContracts := false, crossRefMode := .purposivePt2 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard checkPoint2Docs exResidencyNoContracts == true
#guard (evaluateMap exResidencyNoContracts).outcome == .grantedBinding

-- 7. Granular art. 232(2) docs: treaty_application DOES require contracts (purposive_pt2 refuses)
private def exTreatyNoContracts : MapInput :=
  { purpose := .treatyApplication, hasContracts := false, crossRefMode := .purposivePt2 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard checkPoint2Docs exTreatyNoContracts == false
#guard (evaluateMap exTreatyNoContracts).outcome == .refusedIntakeMissingPt2

-- 8. Granular art. 232(2) docs: court decision only required if courtDecisionExists = true
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard checkPoint2Docs { courtDecisionExists := false, hasCourtDecision := false } == true
#guard checkPoint2Docs { courtDecisionExists := true, hasCourtDecision := false } == false

-- 9. Art. 232(7)(1) carve-out: non-conformity ground applies to treaty_application, NOT residency
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluateMap { purpose := .treatyApplication, groundsConformTreaty := false }).outcome == .refusedConductNonConform
#guard (evaluateMap { purpose := .residency, groundsConformTreaty := false }).outcome == .grantedBinding

-- 10. Art. 232(7)(2) false info refusal (2 working days) & art. 232(9)(1)/(3) conduct terminations
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluateMap { falseInfo := true }).outcome == .refusedConductFalseInfo
#guard (evaluateMap { falseInfo := true }).noticeWorkingDays == 2
#guard (evaluateMap { applicantWithdrew := true }).outcome == .terminatedWithdrawal
#guard (evaluateMap { point3DocsFailedInConduct := true }).outcome == .terminatedMissingPt3

-- 11. Successful MAP binding decision (art. 232(10)-(11), art. 65(8)(4)): 7 working days, partial relief, alreadyInKzTax = true
private def exPartialRelief : MapInput :=
  { disputedTax := 10000000, agreedReliefOverride := some 4000000, alreadyInKzTax := true }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluateMap exPartialRelief).outcome == .grantedBinding
#guard (evaluateMap exPartialRelief).noticeWorkingDays == 7
#guard (evaluateMap exPartialRelief).limitationExtendedArt65 == true
#guard (makeCharge exPartialRelief (evaluateMap exPartialRelief)).due == -4000000
#guard (makeCharge exPartialRelief (evaluateMap exPartialRelief)).credit == 4000000

end KzGlobal.Y2026.Req98Map232
