import DmGlobal.Model

/-!
# Dominica 2026: Country-by-Country (CbC) reporting pecuniary penalties (s. 17(1)-(3))



## Official primary source
- Statute: **Income Tax (Country-by-Country Reporting) Act, 2025** (Act No. 4 of 2025), Commonwealth of Dominica;
  assented to and gazetted 22 May 2025; commenced 1 June 2025 (`s. 1(2)`).
- Official URL: `https://dominica.gov.dm/laws/2025/income_tax_country_by_country_reporting_2025_act_4_of_2025.pdf`
- Held official copy: `global/americas/dm/law/income_tax_cbc_reporting_act_4_2025.pdf`
  (2,020,893 bytes; SHA-256 `645bb6534f9d5201bf01309163a21b3f486de549c5ff84457625648fd7a8d818`).
- Amendment check: `https://dominica.gov.dm/laws-of-dominica?page=1&term=country-by-country&sort=title`
  (checked 2026; single enactment Act No. 4 of 2025, unamended for tax year 2026).
- Year in force: **2026** (commenced 1 June 2025 per `s. 1(2)`; first reporting fiscal year begins on or after
  1 January 2025 per `s. 6(2)`, with first reports due within 12 months after year-end per `s. 6(1)`, i.e., in 2026).
- Sub-national level: none (central government; administered by the Comptroller of Inland Revenue as Competent
  Authority per `s. 3` and `s. 17`).

## Verbatim statutory figures and operative text (currency: XCD / EC$, except MNE threshold in USD)
- `s. 1(2)`: *"This Act is to come into force on the 1st day of June, 2025."*
- `s. 2(1)` (`"Excluded MNE Group"`, threshold `850,000,000` USD): *"a Group which has a total consolidated group
  revenue of less than eight hundred and fifty million United States Dollars during the fiscal year immediately
  preceding the reporting fiscal year as reflected in its consolidated financial statements for that preceding
  fiscal year"*.
- `s. 17(1)` (initial pecuniary penalty `10,000` XCD): *"Notwithstanding section 14, the Comptroller shall impose
  a pecuniary penalty of ten thousand dollars on a relevant enterprise which fails to comply with (a) sections 4,
  5, 6 or 9; (b) a request made by the Competent Authority under section 12; or (c) a notice issued by the
  Competent Authority under section 13."*
- `s. 17(2)` (continuing daily pecuniary penalty `5,000` XCD/day, uncapped): *"A pecuniary penalty imposed under
  subsection (1) is due and payable within the time specified in a notice issued under subsection (3), and where
  the enterprise does not remedy the breach under the Act, the enterprise is liable to a further pecuniary penalty
  of five thousand dollars for each day or part thereof for which the failure continues after the date on which
  the original pecuniary penalty became due and payable."*
- `s. 17(3)(c)-(d)` (payment window `30` days; notice continuing-penalty text `5,000` XCD/day): *"Where an
  enterprise incurs a pecuniary penalty under subsection (1), the Comptroller shall, in writing, notify, the
  enterprise ... (c) that the pecuniary penalty is to be paid within thirty days of the date of service of the
  notice; (d) that failure to pay the pecuniary penalty within the period specified in the notice incurs a further
  pecuniary penalty of five thousand dollars for each day or part thereof for which the failure continues after
  the date on which the original pecuniary penalty became due and payable"*.
- `s. 18(1), (3)`: right of appeal to the Appeal Commissioners within 14 days of service of the notice; the Appeal
  Commissioners *"may confirm or cancel the pecuniary penalty"*.

## Statutory wording divergence between s. 17(2) and s. 17(3)(d)
Subsection `17(2)` conditions the further EC$5,000/day penalty on failure to remedy the underlying breach under
the Act (*"where the enterprise does not remedy the breach under the Act"*), whereas subsection `17(3)(d)`
directs the Comptroller's written notice to state that *"failure to pay the pecuniary penalty within the period
specified in the notice"* incurs the EC$5,000/day penalty. Neither subsection sets a statutory ceiling.
The model defaults to the substantive charging rule in `s. 17(2)` (`cbcDailyTrigger = "s17_2"`) and supports
explicit selection of `"s17_3d"`, `"either"`, or `"both"` for comparative analysis.

## Statutory conditions
- Entity is a relevant enterprise (company / corporate entity, `s. 2(1)`): **modelled** (`g.entity == .company`).
- MNE Group consolidated revenue `>= USD 850,000,000` in preceding fiscal year (`s. 2(1)`): **modelled via input**
  (`cbcConsolidatedGroupRevenueUsd`, `cbcExcludedMneGroup`).
- Constituent-entity filing obligation / surrogate parent entity exemption (`s. 4(1)-(9)`): **input flag**
  (`cbcFilingExempt`).
- Failure to comply with `s. 4`, `s. 5`, `s. 6`, `s. 9`, `s. 12`, or `s. 13` (`s. 17(1)`): **input flag**
  (`cbcBreach` / `cbcNonCompliant` / `cbcNoticeServed` / flag `"cbcBreach"`).
- Written notice served by Comptroller and 30-day payment window (`s. 17(3)(c)`): **modelled**
  (`cbcDaysAfterNoticeDue` or `max 0 (cbcDaysSinceNotice - 30)`).
- Remedy of underlying breach (`s. 17(2)`) vs payment of initial EC$10,000 penalty (`s. 17(3)(d)`): **modelled**
  (`cbcBreachRemedied`, `cbcInitialPenaltyPaid`, `cbcDailyTrigger`).
- Appeal cancellation under `s. 18(3)`: **input flag** (`cbcAppealCancelled`).
- Criminal summary-conviction offences under `ss. 14-16` (fine up to EC$10,000 / 1 year imprisonment; fraudulent
  false return EC$50,000 / 2 years): **not modelled** (criminal court sanctions, not administrative charges).
- Unincorporated enterprises (partnerships, societies, associations without `entity = "company"`): **not modelled**.

## Optional JSON input keys (on `company`, or nested in `company.cbc` / top-level `cbc`, when `entity = "company"`)
- `cbcBreach` (Bool, default `false`): enterprise failed to comply with s. 4, 5, 6, 9, 12, or 13.
  Aliases: `cbcNonCompliant` (Bool), `cbcNoticeServed` (Bool), or `"cbcBreach"` in `company.flags`.
  Also treated as `true` when `cbcDaysAfterNoticeDue > 0` or `cbcDaysSinceNotice > 0`.
- `cbcBreachProvision` (String, default `"s. 4/6"`): statutory section breached (`"s. 4"`, `"s. 5"`, `"s. 6"`,
  `"s. 9"`, `"s. 12"`, `"s. 13"`).
- `cbcConsolidatedGroupRevenueUsd` (Int, default `-1` = unspecified): preceding fiscal year consolidated MNE
  group revenue in USD; if `0 <= rev < 850000000`, the group is an Excluded MNE Group (`s. 2(1)`) and penalty is 0.
- `cbcExcludedMneGroup` (Bool, default `false`): explicit Excluded MNE Group flag (`s. 2(1)`) -> penalty 0.
- `cbcFilingExempt` (Bool, default `false`): surrogate parent entity / UPE threshold exemption (`s. 4(4)-(9)`) -> 0.
- `cbcAppealCancelled` (Bool, default `false`): penalty cancelled by Appeal Commissioners (`s. 18(3)`) -> 0.
- `cbcDaysAfterNoticeDue` (Int, default `0`): days (or part thereof) after the 30-day notice due date during which
  the continuing failure persists.
- `cbcDaysSinceNotice` (Int, default `0`): total days elapsed since service of the Comptroller's written notice;
  used as `max 0 (cbcDaysSinceNotice - 30)` when `cbcDaysAfterNoticeDue <= 0`.
- `cbcBreachRemedied` (Bool, default `false`): whether the underlying breach under the Act was remedied (`s. 17(2)`).
- `cbcInitialPenaltyPaid` (Bool, default `false`): whether the EC$10,000 initial penalty was paid within 30 days
  (`s. 17(3)(d)`).
- `cbcDailyTrigger` (String, default `"s17_2"`): `"s17_2"` (default, substantive rule), `"s17_3d"` (notice rule),
  `"either"`, or `"both"`.
-/

namespace DmGlobal.Y2026.Req31CbcPenalty
open TaxKernel TaxKernel.Global

/-- Initial administrative pecuniary penalty under Act No. 4 of 2025 s. 17(1): EC$10,000. -/
def initialPenaltyXcd : Int := 10000

/-- Continuing daily administrative pecuniary penalty under Act No. 4 of 2025 s. 17(2)-(3): EC$5,000/day. -/
def dailyPenaltyXcd : Int := 5000

/-- Statutory payment window from service of written notice under s. 17(3)(c): 30 days. -/
def noticePaymentDays : Int := 30

/-- Excluded MNE Group threshold under s. 2(1): less than USD 850,000,000 consolidated group revenue. -/
def mneThresholdUsd : Int := 850000000

inductive DailyTrigger where
  | s17_2
  | s17_3d
  | either
  | both
  deriving Repr, BEq, DecidableEq

def DailyTrigger.ofString (s : String) : DailyTrigger :=
  match s with
  | "s17_3d" => .s17_3d
  | "either" => .either
  | "both"   => .both
  | _        => .s17_2

structure CbcFacts where
  breach : Bool := false
  breachProvision : String := "s. 4/6"
  consolidatedGroupRevenueUsd : Int := -1
  excludedMneGroup : Bool := false
  filingExempt : Bool := false
  appealCancelled : Bool := false
  daysAfterNoticeDue : Int := 0
  daysSinceNotice : Int := 0
  breachRemedied : Bool := false
  initialPenaltyPaid : Bool := false
  dailyTrigger : DailyTrigger := .s17_2
  deriving Repr, BEq

private def objVal (j : Lean.Json) (k : String) : Lean.Json :=
  (j.getObjVal? k).toOption.getD Lean.Json.null

private def firstBool (objs : List Lean.Json) (k : String) (dflt : Bool := false) : Bool :=
  match objs with
  | [] => dflt
  | o :: rest =>
    match o.getObjValAs? Bool k with
    | .ok b => b
    | .error _ => firstBool rest k dflt

private def firstInt (objs : List Lean.Json) (k : String) (dflt : Int := 0) : Int :=
  match objs with
  | [] => dflt
  | o :: rest =>
    match o.getObjValAs? Int k with
    | .ok n => n
    | .error _ => firstInt rest k dflt

private def firstStr (objs : List Lean.Json) (k : String) (dflt : String := "") : String :=
  match objs with
  | [] => dflt
  | o :: rest =>
    match o.getObjValAs? String k with
    | .ok s => s
    | .error _ => firstStr rest k dflt

def readFacts (g : CanonGlobal) : CbcFacts :=
  let co := objVal g.raw "company"
  let coCbc := objVal co "cbc"
  let topCbc := objVal g.raw "cbc"
  let objs := [co, coCbc, topCbc, g.raw]
  let daysAfter := firstInt objs "cbcDaysAfterNoticeDue" 0
  let daysSince := firstInt objs "cbcDaysSinceNotice" 0
  let flagBreach := g.company.flags.contains "cbcBreach"
  let explicitBreach :=
    firstBool objs "cbcBreach" false
    || firstBool objs "cbcNonCompliant" false
    || firstBool objs "cbcNoticeServed" false
    || flagBreach
    || daysAfter > 0
    || daysSince > 0
  { breach := explicitBreach,
    breachProvision := firstStr objs "cbcBreachProvision" "s. 4/6",
    consolidatedGroupRevenueUsd := firstInt objs "cbcConsolidatedGroupRevenueUsd" (-1),
    excludedMneGroup := firstBool objs "cbcExcludedMneGroup" false,
    filingExempt := firstBool objs "cbcFilingExempt" false,
    appealCancelled := firstBool objs "cbcAppealCancelled" false,
    daysAfterNoticeDue := daysAfter,
    daysSinceNotice := daysSince,
    breachRemedied := firstBool objs "cbcBreachRemedied" false,
    initialPenaltyPaid := firstBool objs "cbcInitialPenaltyPaid" false,
    dailyTrigger := DailyTrigger.ofString (firstStr objs "cbcDailyTrigger" "s17_2") }

def isExcludedGroup (f : CbcFacts) : Bool :=
  f.excludedMneGroup || (f.consolidatedGroupRevenueUsd >= 0 && f.consolidatedGroupRevenueUsd < mneThresholdUsd)

def isLiable (f : CbcFacts) : Bool :=
  f.breach && !isExcludedGroup f && !f.filingExempt && !f.appealCancelled

/-- Continuing days (or part thereof) after the 30-day payment period specified in the s. 17(3)(c) notice. -/
def continuingDays (f : CbcFacts) : Int :=
  if f.daysAfterNoticeDue > 0 then f.daysAfterNoticeDue
  else pos (f.daysSinceNotice - noticePaymentDays)

/-- Whether the continuing daily penalty under s. 17(2)/(3)(d) is triggered under the selected reading. -/
def dailyApplies (f : CbcFacts) : Bool :=
  match f.dailyTrigger with
  | .s17_2  => !f.breachRemedied
  | .s17_3d => !f.initialPenaltyPaid
  | .either => !f.breachRemedied || !f.initialPenaltyPaid
  | .both   => !f.breachRemedied && !f.initialPenaltyPaid

/-- Initial EC$10,000 pecuniary penalty under s. 17(1). -/
def initialDue (f : CbcFacts) : Int :=
  if isLiable f then initialPenaltyXcd else 0

/-- Continuing EC$5,000/day pecuniary penalty under s. 17(2)-(3), uncapped. -/
def dailyDue (f : CbcFacts) : Int :=
  if isLiable f && dailyApplies f then dailyPenaltyXcd * continuingDays f else 0

/-- Combined CbC administrative pecuniary penalty under s. 17(1)-(3). -/
def totalDue (f : CbcFacts) : Int :=
  initialDue f + dailyDue f

def initialStatute : String :=
  "Income Tax (Country-by-Country Reporting) Act, 2025 (Act No. 4 of 2025) s. 17(1), in force 1.6.2025 (2026): " ++
  "pecuniary penalty of EC$10,000 on a relevant enterprise failing to comply with s. 4, 5, 6, 9, 12 or 13"

def dailyStatute (t : DailyTrigger) : String :=
  let basis := match t with
    | .s17_2  => "s. 17(2) substantive wording (underlying breach unremedied)"
    | .s17_3d => "s. 17(3)(d) notice wording (initial penalty unpaid within 30 days)"
    | .either => "s. 17(2) or s. 17(3)(d) (either condition unsatisfied)"
    | .both   => "s. 17(2) and s. 17(3)(d) (both conditions unsatisfied)"
  "Income Tax (Country-by-Country Reporting) Act, 2025 (Act No. 4 of 2025) s. 17(2)-(3), in force 1.6.2025 (2026): " ++
  "further pecuniary penalty of EC$5,000 per day or part thereof after the 30-day notice period, uncapped (" ++ basis ++ ")"

def cbcCharges (f : CbcFacts) : List Charge :=
  if !isLiable f then [] else
  let initCh := flatCharge .cit "CbC reporting pecuniary penalty (initial)" initialPenaltyXcd
    (event := s!"cbc breach ({f.breachProvision})") (statute := initialStatute)
  let days := continuingDays f
  let dailyCh :=
    if days > 0 && dailyApplies f then
      [charge .cit "CbC reporting pecuniary penalty (daily)" days id (fun d => dailyPenaltyXcd * d)
        (event := s!"cbc continuing ({days} days)") (statute := dailyStatute f.dailyTrigger)]
    else []
  initCh :: dailyCh

def cbcPenalty26 : Family :=
  { name := "1200 CbC reporting pecuniary penalty",
    covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else cbcCharges (readFacts g) }

def notes26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  let f := readFacts g
  if !isLiable f then [] else
  let days := continuingDays f
  if days > 0 && f.breachRemedied != f.initialPenaltyPaid then
    ["Act No. 4 of 2025 s. 17(2) conditions the EC$5,000/day penalty on not remedying the underlying breach, " ++
     "whereas s. 17(3)(d) states that failure to pay the initial EC$10,000 penalty within 30 days incurs the daily " ++
     "penalty; the two conditions diverge on these inputs (use cbcDailyTrigger = \"s17_2\" or \"s17_3d\" to compare)"]
  else []

-- Unit checks against Act No. 4 of 2025 ss. 2(1), 17(1)-(3), 18(3)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalDue {} == 0
#guard totalDue { breach := true } == 10000
#guard totalDue { breach := true, daysAfterNoticeDue := 30 } == 160000
#guard dailyDue { breach := true, daysAfterNoticeDue := 30 } == 150000
#guard totalDue { breach := true, daysAfterNoticeDue := 365 } == 1835000
#guard continuingDays { breach := true, daysSinceNotice := 30 } == 0
#guard continuingDays { breach := true, daysSinceNotice := 45 } == 15
#guard totalDue { breach := true, daysSinceNotice := 45 } == 85000
-- Excluded MNE Group boundary: USD 850,000,000 (s. 2(1))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalDue { breach := true, daysAfterNoticeDue := 30, consolidatedGroupRevenueUsd := 849999999 } == 0
#guard totalDue { breach := true, daysAfterNoticeDue := 30, consolidatedGroupRevenueUsd := 850000000 } == 160000
#guard totalDue { breach := true, daysAfterNoticeDue := 30, excludedMneGroup := true } == 0
#guard totalDue { breach := true, daysAfterNoticeDue := 30, filingExempt := true } == 0
#guard totalDue { breach := true, daysAfterNoticeDue := 30, appealCancelled := true } == 0
-- Statutory wording divergence: s. 17(2) (remedy breach) vs s. 17(3)(d) (pay initial penalty)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalDue { breach := true, daysAfterNoticeDue := 30, breachRemedied := true, initialPenaltyPaid := false, dailyTrigger := .s17_2 } == 10000
#guard totalDue { breach := true, daysAfterNoticeDue := 30, breachRemedied := true, initialPenaltyPaid := false, dailyTrigger := .s17_3d } == 160000
#guard totalDue { breach := true, daysAfterNoticeDue := 30, breachRemedied := false, initialPenaltyPaid := true, dailyTrigger := .s17_2 } == 160000
#guard totalDue { breach := true, daysAfterNoticeDue := 30, breachRemedied := false, initialPenaltyPaid := true, dailyTrigger := .s17_3d } == 10000

end DmGlobal.Y2026.Req31CbcPenalty

-- B6 statute tests: begin (US dollars; expected values from the anchored threshold (DmGlobal/Anchors.lean); not the model's output)
/- Income Tax (Country-by-Country Reporting) Act 4 of 2025 s. 2 (1): an MNE group with consolidated group revenue below USD 850 000 000 in the preceding year is an excluded
   group: 849 999 999 excluded; 850 000 000 not excluded; not given: not excluded. -/
-- provenance: statute (Income Tax (Country-by-Country Reporting) Act 4 of 2025 s. 2 (1) "Excluded MNE Group": revenue "of less than eight hundred and fifty million United States dollars", via anchor anchor_DmGlobal_Y2026_Req31CbcPenalty_mneThresholdUsd)
#guard DmGlobal.Y2026.Req31CbcPenalty.isExcludedGroup { consolidatedGroupRevenueUsd := 849999999 } == true
#guard DmGlobal.Y2026.Req31CbcPenalty.isExcludedGroup { consolidatedGroupRevenueUsd := 850000000 } == false
#guard DmGlobal.Y2026.Req31CbcPenalty.isExcludedGroup {} == false
-- B6 statute tests: end
