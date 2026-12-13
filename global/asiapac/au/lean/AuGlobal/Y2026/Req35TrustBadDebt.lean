import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Australia 2026: Non-fixed trust bad-debt deduction rules (ITAA 1936 Sch 2F ss. 267-25, 267-65 & s. 63G)

Federal (Commonwealth of Australia) rules for bad-debt deductions claimed by non-fixed trusts
in tax year 2026 (Australian income year 2025-26 / model year key `2026`).

## Official primary sources (all verified 2026-07-01 compilations)
1. **Income Tax Assessment Act 1936 (Cth), Volume 5 (Schedule 2F: Trust losses and other deductions)**,
   compilation in force 2026-07-01:
   `https://www.legislation.gov.au/C1936A00027/2026-07-01/2026-07-01/text/original/epub/OEBPS/document_5/document_5.html`
   SHA256: `13453f603fc9d2892d16499b8f07669ea4db0bcda129b4cc09f37dec5a133295`
2. **Income Tax Assessment Act 1936 (Cth), Volume 1 (ss. 63, 63E, 63G)**,
   compilation in force 2026-07-01:
   `https://www.legislation.gov.au/C1936A00027/2026-07-01/2026-07-01/text/original/epub/OEBPS/document_1/document_1.html`
   SHA256: `00295421f448e52ac8788542a187e929019d09ccf16ee1e4a674ef781b415a88`
3. **Income Tax Assessment Act 1936 (Cth), Volume 2 (Division 6, s. 99A)**,
   compilation in force 2026-07-01:
   `https://www.legislation.gov.au/C1936A00027/2026-07-01/2026-07-01/text/original/epub/OEBPS/document_2/document_2.html`
   SHA256: `6078adfecdde3e7db000138a65a48dfa00b85e2e251308fe1c032377db1178b7`
4. **Income Tax Assessment Act 1997 (Cth), Volume 1 (ss. 8-1, 25-35)**,
   Compilation No. 266, in force 2026-07-01 (held copy `au_itaa1997_vol1_20260701.pdf`):
   SHA256: `3de315bd450f12e06febd3af8433375f7f2962085f06d630c9e1873893361a14`
5. **Income Tax Rates Act 1986 (Cth) (s. 12(9), s. 23(2), s. 23AA)**,
   compilation in force 2026-07-01:
   `https://www.legislation.gov.au/C2004A03348/2026-07-01/2026-07-01/text/original/epub/OEBPS/document_1/document_1.html`
   SHA256: `b94c4791aa25df22193ac73fd3a4225e23cf47094e4b0367debeb5cbd5ad0604`

## Verbatim statutory provisions (in force 2026-07-01)
- **ITAA 1936 s. 63G** (last-day bad debts of any trust):
  "If: (a) a deduction is allowable from a trust's assessable income of any year of income:
  (i) under former section 51 of this Act, under section 63 of this Act or under section 8-1 or 25-35 of the
  Income Tax Assessment Act 1997 in respect of the writing off of the whole or part of a debt as bad; or
  (ii) under subsection 63E(3) or (4) in respect of the extinguishment of the whole or part of a debt; and
  (b) the debt was incurred as well as written off or extinguished on the last day of the year of income;
  the deduction is not allowable."
- **ITAA 1936 Sch 2F s. 267-25(1)-(2)** (earlier-year debts of non-fixed trusts):
  "(1) This section applies to a trust that: (a) can deduct in the income year an amount:
  (i) under section 51 or 63, or under section 8-1 or 25-35 of the Income Tax Assessment Act 1997,
  in respect of the writing off of the whole or part of a debt, incurred in an earlier income year, as bad; or
  (ii) under subsection 63E(3) or (4) in respect of a debt/equity swap relating to the whole or part of a debt
  incurred in an earlier income year; and
  (b) was a non-fixed trust at any time in the period (the test period) beginning on the day the debt was
  incurred and ending at the end of the income year; and
  (c) was not an excepted trust at all times in the test period.
  (2) The trust cannot deduct the amount unless it meets:
  the condition in subsection 267-30(2) (if applicable); and
  the condition in section 267-35; and
  the condition in subsection 267-40(2) (if applicable); and
  the condition in section 267-45."
- **ITAA 1936 Sch 2F s. 267-65(1)-(2)** (current-year debts of non-fixed trusts):
  "(1) This section applies to a trust that: (a) can deduct in the income year (the test period) an amount:
  (i) under section 51 or 63 in respect of the writing off of the whole or part of a debt, incurred in the
  income year, as bad; or
  (ii) under subsection 63E(3) or (4) in respect of a debt/equity swap relating to the whole or part of a debt
  incurred in the income year; and
  (b) was a non-fixed trust at any time in the test period; and
  (c) was not an excepted trust at all times in the test period.
  (2) The trust cannot deduct the amount unless it meets:
  the condition in subsection 267-70(2) (if applicable); and
  the condition in section 267-75."
  Note on enacted wording: unlike s. 267-25(1)(a)(i) and s. 63G(a)(i), the enacted 2026 text of
  s. 267-65(1)(a)(i) names only "section 51 or 63" and does not list section 8-1 or 25-35 of the ITAA 1997.
  Accordingly, a current-year bad debt written off under ITAA 1997 s. 25-35 or s. 8-1 (outside s. 63G)
  is not within s. 267-65(1)(a)(i), whereas a current-year debt/equity swap under s. 63E(3)/(4) or a deduction
  under s. 51/63 is within s. 267-65(1).
- **ITAA 1936 Sch 2F Div 272**:
  s. 272-70 ("A trust is a non-fixed trust if it is not a fixed trust");
  s. 272-100 (excepted trust: family trust under s. 272-75/272-80, complying super fund/ADF/PST,
  deceased estate within 5 years, wholly exempt fixed unit trust, designated infrastructure project entity).
- **ITRA 1986 s. 12(9)** (default trustee assessment rate under ITAA 1936 s. 99A):
  "The rate of tax payable by a trustee in respect of the net income of a trust estate in respect of which
  the trustee is liable, under section 99A of the Assessment Act, to be assessed and to pay tax is 45%."
- **ITRA 1986 s. 23(2) & s. 23AA** (optional corporate beneficiary rates):
  25% (`2500` bp) for a base rate entity; 30% (`3000` bp) otherwise.

## Provision conditions and modelling status
- Non-fixed trust at any time in test period (s. 267-25(1)(b), s. 267-65(1)(b), s. 272-70): **input flag**
  (`trustType`, `nonFixedTrust`, or `flags` containing `"nonFixedTrust"`/`"discretionaryTrust"`).
- Not an excepted trust at all times in test period (s. 267-25(1)(c), s. 267-65(1)(c), s. 272-100): **input flag**
  (`exceptedTrust`, `familyTrustElection`, or `trustType` in `{"family", "excepted"}`).
- Deduction provision and debt timing (earlier year vs current year; ITAA 1997 ss. 25-35/8-1 vs ITAA 1936 ss. 63E/51/63):
  **modelled** via `earlierYearBadDebt`, `currentYearBadDebt`, `trustBadDebt`/`badDebtAmount`, `badDebtIncurredYear`,
  and `badDebtProvision`.
- Same last day of income year (ITAA 1936 s. 63G): **modelled** via `debtLastDay` (applies to any trust).
- Pattern of distributions test (s. 267-30(1)-(2), Div 269 Subdiv 269-D): applicability and pass/fail **input flags**
  (`patternTestApplicable`, `passesPatternTest`); underlying 6-year distribution history tracing **not modelled**.
- Prior failure of pattern of distributions test (s. 267-35): **input flag** (`previouslyFailedPatternTest`).
- 50% stake test and Commissioner discretion (s. 267-40(1)-(3), s. 267-70(1)-(3), Div 269 Subdiv 269-C):
  applicability, pass/fail, and discretion **input flags** (`stakeTestApplicable`, `passesStakeTest`,
  `commissionerStakeDiscretion`); underlying fixed-entitlement tracing **not modelled**.
- Control test (s. 267-45, s. 267-75, Div 269 Subdiv 269-E): **input flag** (`passesControlTest` or `controlChanged`);
  underlying group-control tracing **not modelled**. When neither flag is supplied, the mandatory control condition
  defaults to not met (`false`).
- Fixed-trust bad-debt rules (Subdiv 266-B/C/D) and income-injection test (Div 270): **not modelled**.
- Division 6 beneficiary allocation across individual marginal brackets: **not modelled**; defaults to s. 99A
  trustee rate (45%, `4500` bp), with optional `trustBeneficiaryType` (`"trustee99A"`, `"companyBre"`, `"company"`)
  or explicit `trustTaxRateBp` override (0..10000).

## Input keys (all optional, read on `company` when `entity` is `"company"`)
When none of the bad-debt amount keys (`earlierYearBadDebt`, `currentYearBadDebt`, `trustBadDebt`, `badDebtAmount`)
is positive, this family emits `[]` and leaves all existing lines unchanged.
- `trustType` : String (`"nonFixed"` | `"discretionary"` | `"fixed"` | `"family"` | `"excepted"`)
- `nonFixedTrust` : Bool
- `exceptedTrust` : Bool (default `false`)
- `familyTrustElection` : Bool (default `false`; excepted trust under s. 272-100(a))
- `earlierYearBadDebt` : Int (AUD, debt incurred in an earlier income year → s. 267-25)
- `currentYearBadDebt` : Int (AUD, debt incurred in the current income year → s. 267-65 / s. 63G)
- `trustBadDebt` / `badDebtAmount` : Int (AUD, generic debt routed by `badDebtIncurredYear`)
- `badDebtIncurredYear` : String (`"earlier"` default | `"current"`)
- `badDebtProvision` : String (`"itaa1997_25_35"` default | `"itaa1997_8_1"` | `"itaa1936_63E"` | `"itaa1936_51"` | `"itaa1936_63"`)
- `debtLastDay` : Bool (default `false`; ITAA 1936 s. 63G)
- `patternTestApplicable` : Bool (default `false`; s. 267-30(1))
- `passesPatternTest` : Bool (default `false`; s. 267-30(2))
- `previouslyFailedPatternTest` : Bool (default `false`; s. 267-35)
- `stakeTestApplicable` : Bool (default `false`; s. 267-40(1) / s. 267-70(1))
- `passesStakeTest` : Bool (default `false`; s. 267-40(2) / s. 267-70(2))
- `commissionerStakeDiscretion` : Bool (default `false`; s. 267-40(3) / s. 267-70(3))
- `passesControlTest` : Bool (s. 267-45 / s. 267-75)
- `controlChanged` : Bool (inverse alias for `passesControlTest` when `passesControlTest` is omitted)
- `trustBeneficiaryType` : String (`"trustee99A"` default 4500 bp | `"companyBre"` 2500 bp | `"company"` 3000 bp)
- `trustTaxRateBp` : Int (optional explicit rate in basis points, 0..10000)
-/

namespace AuGlobal.Y2026.Req35TrustBadDebt
open TaxKernel TaxKernel.Global

/-- Deduction provision claimed for the bad-debt write-off or debt/equity swap. -/
inductive BadDebtProvision where
  /-- ITAA 1997 s. 25-35 (ordinary bad-debt write-off). -/
  | itaa1997_25_35
  /-- ITAA 1997 s. 8-1 (general deduction bad-debt write-off). -/
  | itaa1997_8_1
  /-- ITAA 1936 s. 63E(3) or (4) (debt/equity swap extinguishment). -/
  | itaa1936_63E
  /-- ITAA 1936 former s. 51 (legacy). -/
  | itaa1936_51
  /-- ITAA 1936 s. 63 (Div 16E deeming / legacy). -/
  | itaa1936_63
  deriving BEq, Repr

/-- Parsed trust bad-debt input record. -/
structure Input where
  isTrust : Bool := false
  isNonFixed : Bool := false
  isExcepted : Bool := false
  earlierYearBadDebt : Int := 0
  currentYearBadDebt : Int := 0
  provision : BadDebtProvision := .itaa1997_25_35
  debtLastDay : Bool := false
  patternTestApplicable : Bool := false
  passesPatternTest : Bool := false
  previouslyFailedPatternTest : Bool := false
  stakeTestApplicable : Bool := false
  passesStakeTest : Bool := false
  commissionerStakeDiscretion : Bool := false
  passesControlTest : Bool := false
  rateBp : Int := 4500
  /-- L018 (reviewer D4 2026-12-12): the facts the reader took as a default because the input does not give them (or gives
  a value outside the list), one note each (`readInput`) -/
  assumed : List String := []
  deriving BEq, Repr

/-- Result of evaluating ITAA 1936 s. 63G and Sch 2F ss. 267-25 and 267-65. `assumed` (L018, reviewer D4 2026-12-12): the
input facts the result rests on that were not given and were read as a default (the trust's type, the provision, the
control test, the beneficiary rate). Until now the result could not say that a denial rested on an absent fact (an
absent control test reads as failed, so the deduction is denied); each is now reported in `unsupported`. -/
structure Eval where
  deniedEarlier : Int := 0
  deniedCurrent : Int := 0
  deniedLastDay : Int := 0
  allowedCurrentUnlisted : Int := 0
  assumed : List String := []
  deriving BEq, Repr

def Eval.totalDenied (e : Eval) : Int :=
  e.deniedEarlier + e.deniedCurrent + e.deniedLastDay

def parseProvision (s : String) : BadDebtProvision :=
  match s with
  | "itaa1997_8_1" | "s8-1" | "8-1" => .itaa1997_8_1
  | "itaa1936_63E" | "s63E" | "63E" | "debtEquitySwap" => .itaa1936_63E
  | "itaa1936_51" | "s51" | "51" => .itaa1936_51
  | "itaa1936_63" | "s63" | "63" => .itaa1936_63
  | _ => .itaa1997_25_35

/-- Whether the deduction provision falls within s. 267-25(1)(a)(i)-(ii) (all five provisions are listed). -/
def inScope267_25 (_ : BadDebtProvision) : Bool := true

/-- Whether the deduction provision falls within the enacted 2026 text of s. 267-65(1)(a)(i)-(ii).
    s. 267-65(1)(a)(i) lists only "section 51 or 63" (omitting ITAA 1997 ss. 8-1 and 25-35);
    s. 267-65(1)(a)(ii) lists "subsection 63E(3) or (4)". -/
def inScope267_65 : BadDebtProvision → Bool
  | .itaa1997_25_35 => false
  | .itaa1997_8_1   => false
  | .itaa1936_63E   => true
  | .itaa1936_51    => true
  | .itaa1936_63    => true

/-- Whether s. 267-25(2) conditions are all satisfied (earlier-year debts of non-fixed trusts). -/
def passes267_25 (inp : Input) : Bool :=
  let patOk := !inp.patternTestApplicable || inp.passesPatternTest
  let prevOk := !inp.previouslyFailedPatternTest
  let stakeOk := !inp.stakeTestApplicable || inp.passesStakeTest || inp.commissionerStakeDiscretion
  let ctrlOk := inp.passesControlTest
  patOk && prevOk && stakeOk && ctrlOk

/-- Whether s. 267-65(2) conditions are all satisfied (current-year debts of non-fixed trusts).
    Note: s. 267-65(2) requires only s. 267-70(2) (stake test, if applicable) and s. 267-75 (control test). -/
def passes267_65 (inp : Input) : Bool :=
  let stakeOk := !inp.stakeTestApplicable || inp.passesStakeTest || inp.commissionerStakeDiscretion
  let ctrlOk := inp.passesControlTest
  stakeOk && ctrlOk

/-- Core statutory evaluator for ITAA 1936 s. 63G and Sch 2F ss. 267-25 and 267-65. -/
def evaluate (inp : Input) : Eval :=
  let eAmt := pos inp.earlierYearBadDebt
  let cAmt := pos inp.currentYearBadDebt
  if !inp.isTrust || (eAmt == 0 && cAmt == 0) then {} else
  -- ITAA 1936 s. 63G applies to any trust where a current-year debt is incurred and written off on the last day.
  let (deniedLD, remCurr) :=
    if inp.debtLastDay && cAmt > 0 then (cAmt, 0) else (0, cAmt)
  -- Sch 2F ss. 267-25 and 267-65 apply only to non-fixed trusts that are not excepted trusts throughout the test period.
  if !inp.isNonFixed || inp.isExcepted then
    { deniedLastDay := deniedLD, assumed := inp.assumed }
  else
    let deniedE :=
      if eAmt > 0 && inScope267_25 inp.provision && !passes267_25 inp then eAmt else 0
    let (deniedC, allowedUnlisted) :=
      if remCurr <= 0 then (0, 0)
      else if inScope267_65 inp.provision then
        (if !passes267_65 inp then remCurr else 0, 0)
      else
        (0, remCurr)
    { deniedEarlier := deniedE, deniedCurrent := deniedC,
      deniedLastDay := deniedLD, allowedCurrentUnlisted := allowedUnlisted, assumed := inp.assumed }

/-- Default and override tax rates in basis points (ITRA 1986 ss. 12(9), 23(2), 23AA). -/
def resolveRateBp (co : Lean.Json) : Int :=
  if TaxKernel.K.«trustTaxRateBp».has co then
    max 0 (min BP (TaxKernel.K.«trustTaxRateBp».int co))
  else
    match TaxKernel.K.«trustBeneficiaryType».str co with
    | "companyBre" => 2500
    | "company"    => 3000
    | _            => 4500

def readInput (g : CanonGlobal) : Input :=
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let tType := TaxKernel.K.«trustType».str co
  let hasFlag (f : String) : Bool := g.company.flags.contains f
  let hasNonFixedFlag := hasFlag "nonFixedTrust" || hasFlag "discretionaryTrust"
  let hasFixedFlag := hasFlag "fixedTrust"
  let isExcepted :=
    TaxKernel.K.«exceptedTrust».bool co || TaxKernel.K.«familyTrustElection».bool co ||
    tType == "family" || tType == "excepted" || hasFlag "familyTrust" || hasFlag "exceptedTrust"
  let isNonFixed :=
    if TaxKernel.K.«nonFixedTrust».has co then TaxKernel.K.«nonFixedTrust».bool co
    else if tType == "nonFixed" || tType == "discretionary" then true
    else if tType == "fixed" || tType == "family" || tType == "excepted" then false
    else if hasNonFixedFlag then true
    else if hasFixedFlag then false
    else false
  let isTrust :=
    isNonFixed || isExcepted || tType == "fixed" || hasFixedFlag ||
    TaxKernel.K.«trustType».has co || TaxKernel.K.«nonFixedTrust».has co || TaxKernel.K.«trustBadDebt».has co
  let genericAmt :=
    if TaxKernel.K.«trustBadDebt».has co then pos (TaxKernel.K.«trustBadDebt».int co)
    else if TaxKernel.K.«badDebtAmount».has co then pos (TaxKernel.K.«badDebtAmount».int co)
    else 0
  let incurredYear := TaxKernel.K.«badDebtIncurredYear».str co
  let earlierAmt :=
    pos (TaxKernel.K.«earlierYearBadDebt».int co) +
    (if incurredYear != "current" then genericAmt else 0)
  let currentAmt :=
    pos (TaxKernel.K.«currentYearBadDebt».int co) +
    (if incurredYear == "current" then genericAmt else 0)
  let passesCtrl :=
    if TaxKernel.K.«passesControlTest».has co then TaxKernel.K.«passesControlTest».bool co
    else if TaxKernel.K.«controlChanged».has co then !TaxKernel.K.«controlChanged».bool co
    else false
  { isTrust := isTrust,
    isNonFixed := isNonFixed,
    isExcepted := isExcepted,
    earlierYearBadDebt := earlierAmt,
    currentYearBadDebt := currentAmt,
    provision := parseProvision (TaxKernel.K.«badDebtProvision».str co),
    debtLastDay := TaxKernel.K.«debtLastDay».bool co,
    patternTestApplicable := TaxKernel.K.«patternTestApplicable».bool co,
    passesPatternTest := TaxKernel.K.«passesPatternTest».bool co,
    previouslyFailedPatternTest := TaxKernel.K.«previouslyFailedPatternTest».bool co,
    stakeTestApplicable := TaxKernel.K.«stakeTestApplicable».bool co,
    passesStakeTest := TaxKernel.K.«passesStakeTest».bool co,
    commissionerStakeDiscretion := TaxKernel.K.«commissionerStakeDiscretion».bool co,
    passesControlTest := passesCtrl,
    rateBp := resolveRateBp co,
    assumed :=
      (if !(TaxKernel.K.«nonFixedTrust».has co) && !(["nonFixed", "discretionary", "fixed", "family", "excepted"].contains tType)
          && !hasNonFixedFlag && !hasFixedFlag then
        ["trust type not given (nonFixedTrust, trustType, flags): read as a fixed trust, so Sch 2F ss. 267-25 and 267-65 are not applied"]
       else []) ++
      (let pv := TaxKernel.K.«badDebtProvision».str co
       if pv == "" then ["badDebtProvision not given: read as ITAA 1997 s. 25-35"]
       else if parseProvision pv == .itaa1997_25_35 && !(["itaa1997_25_35", "s25-35", "25-35"].contains pv) then
         [s!"badDebtProvision \"{pv}\" not recognised: read as ITAA 1997 s. 25-35"]
       else []) ++
      (if !(TaxKernel.K.«passesControlTest».has co) && !(TaxKernel.K.«controlChanged».has co) then
        ["control test not given (passesControlTest, controlChanged): read as failed (s. 267-45 / 267-75 not met)"]
       else []) ++
      (if !(TaxKernel.K.«trustTaxRateBp».has co)
          && !(["companyBre", "company"].contains (TaxKernel.K.«trustBeneficiaryType».str co)) then
        ["beneficiary not given (trustTaxRateBp, trustBeneficiaryType): taxed at the 45 % s. 99A trustee rate (ITRA 1986 s. 12(9))"]
       else []) }

def statuteNote (e : Eval) (rateBp : Int) : String :=
  let parts : List String :=
    (if e.deniedEarlier > 0 then [s!"ITAA 1936 Sch 2F s. 267-25 (earlier-year debt denied: {e.deniedEarlier})"] else []) ++
    (if e.deniedCurrent > 0 then [s!"ITAA 1936 Sch 2F s. 267-65 (current-year debt denied: {e.deniedCurrent})"] else []) ++
    (if e.deniedLastDay > 0 then [s!"ITAA 1936 s. 63G (last-day debt denied: {e.deniedLastDay})"] else [])
  let rateCite :=
    if rateBp == 4500 then "ITRA 1986 s. 12(9) (45% s. 99A trustee rate)"
    else if rateBp == 2500 then "ITRA 1986 ss. 23(2)(a), 23AA (25% base rate entity)"
    else if rateBp == 3000 then "ITRA 1986 s. 23(2)(b) (30% company rate)"
    else s!"override trustTaxRateBp={rateBp} bp"
  String.intercalate "; " parts ++ s!"; {rateCite}"

def taxDue (denied : Int) (rateBp : Int) : Int :=
  if denied <= 0 then 0 else divR .down (denied * rateBp) BP

def family : Family :=
  { name := "1300 non-fixed trust bad-debt deduction rules (ITAA 1936 Sch 2F ss. 267-25, 267-65; s. 63G)",
    covers := [],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let inp := readInput g
      let e := evaluate inp
      let denied := e.totalDenied
      if denied <= 0 then [] else
      let due := taxDue denied inp.rateBp
      [flatCharge .incomeOther
        "Non-fixed trust bad-debt deduction denial (ITAA 1936 Sch 2F)"
        due
        (base := denied)
        (statute := statuteNote e inp.rateBp)] }

def unsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  let inp := readInput g
  if !inp.isTrust || (inp.earlierYearBadDebt <= 0 && inp.currentYearBadDebt <= 0) then [] else
  let e := evaluate inp
  let n1 :=
    if e.allowedCurrentUnlisted > 0 then
      ["ITAA 1936 Sch 2F s. 267-65(1)(a)(i): enacted 2026 text lists only s. 51 and s. 63 (not ITAA 1997 ss. 8-1 or 25-35); current-year ITAA 1997 bad-debt write-off outside s. 63G is not denied under s. 267-65"]
    else []
  let n2 :=
    if e.totalDenied > 0 then
      ["ITAA 1936 Sch 2F Div 269/270 & Div 6: pattern/stake/control test flags taken as inputs; Div 270 income-injection test and individual beneficiary bracket allocation are not modelled"]
    else []
  n1 ++ n2 ++ (if e.totalDenied > 0 || e.allowedCurrentUnlisted > 0 then e.assumed.map (s!"assumed input: " ++ ·) else [])

-- Unit verification guards
-- 1. Non-fixed trust, earlier-year bad debt ($100,000), fails control test → denied under s. 267-25, 45% s. 99A rate = $45,000.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, earlierYearBadDebt := 100000 }
  e.deniedEarlier == 100000 && e.totalDenied == 100000 && taxDue e.totalDenied 4500 == 45000

-- 2. Non-fixed trust, earlier-year bad debt, passes all applicable s. 267-25(2) tests → allowed ($0).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, earlierYearBadDebt := 100000,
                      patternTestApplicable := true, passesPatternTest := true,
                      stakeTestApplicable := true, passesStakeTest := true,
                      passesControlTest := true }
  e.totalDenied == 0

-- 3. Non-fixed trust, earlier-year bad debt, fails pattern test (s. 267-30(2)) → denied ($100,000).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, earlierYearBadDebt := 100000,
                      patternTestApplicable := true, passesPatternTest := false,
                      passesControlTest := true }
  e.deniedEarlier == 100000

-- 4. Non-fixed trust, earlier-year bad debt, previously failed pattern test (s. 267-35) → denied.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, earlierYearBadDebt := 100000,
                      previouslyFailedPatternTest := true, passesControlTest := true }
  e.deniedEarlier == 100000

-- 5. Non-fixed trust, earlier-year bad debt, fails stake test but Commissioner discretion (s. 267-40(3)) → allowed.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, earlierYearBadDebt := 100000,
                      stakeTestApplicable := true, passesStakeTest := false,
                      commissionerStakeDiscretion := true, passesControlTest := true }
  e.totalDenied == 0

-- 6. Family trust (excepted trust under s. 272-100(a)) → exempt from Sch 2F s. 267-25.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, isExcepted := true,
                      earlierYearBadDebt := 100000 }
  e.totalDenied == 0

-- 7. Non-fixed trust, current-year bad debt under ITAA 1997 s. 25-35 (not last day) → NOT within enacted s. 267-65(1)(a)(i).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, currentYearBadDebt := 100000,
                      provision := .itaa1997_25_35, passesControlTest := false }
  e.totalDenied == 0 && e.allowedCurrentUnlisted == 100000

-- 8. Non-fixed trust, current-year debt/equity swap under ITAA 1936 s. 63E(3)/(4), fails control test → denied under s. 267-65(1)(a)(ii).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, currentYearBadDebt := 100000,
                      provision := .itaa1936_63E, passesControlTest := false }
  e.deniedCurrent == 100000 && taxDue e.totalDenied 4500 == 45000

-- 9. Non-fixed trust, current-year s. 63E swap, fails pattern test ONLY (passes control & stake) → allowed under s. 267-65(2)
--    (pattern of distributions test is not a condition of s. 267-65(2)).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, currentYearBadDebt := 100000,
                      provision := .itaa1936_63E,
                      patternTestApplicable := true, passesPatternTest := false,
                      passesControlTest := true }
  e.totalDenied == 0

-- 10. Any trust (including excepted/fixed), debt incurred and written off on last day of income year → denied under s. 63G.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := false, isExcepted := true,
                      currentYearBadDebt := 100000, provision := .itaa1997_25_35,
                      debtLastDay := true }
  e.deniedLastDay == 100000 && taxDue e.totalDenied 4500 == 45000

-- 12. L018 (reviewer D4): a reader default the result rests on is carried into the result (and reported in `unsupported`).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let e := evaluate { isTrust := true, isNonFixed := true, earlierYearBadDebt := 100000, assumed := ["x"] }
  e.deniedEarlier == 100000 && e.assumed == ["x"]

-- 11. Corporate beneficiary rate (BRE 25% = $25,000; non-BRE 30% = $30,000).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxDue 100000 2500 == 25000
#guard taxDue 100000 3000 == 30000

end AuGlobal.Y2026.Req35TrustBadDebt
