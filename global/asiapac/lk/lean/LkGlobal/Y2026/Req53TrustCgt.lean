import LkGlobal.ChargeIds
import LkGlobal.Y2026.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Sri Lanka 2026: trust capital gains tax — First Schedule para 3 (2) (a) (30 %) vs para 3 (3) (10 %) schedule

Tax year: YA 2026/27 (key `2026`, national / central government).

## Official statutory sources (held official IRD PDFs)
1. **Inland Revenue (Amendment) Act, No. 11 of 2026** (certified 3 June 2026; Gazette Supplement Part II of 5 June 2026):
   - URL: `https://www.ird.gov.lk/en/publications/acts_income%20tax_2017/ir_act_no_11-2026_e.pdf`
   - Held copy: `exchange/law/LK/lk_ira_amendment11_2026_adj16.pdf`
   - SHA-256: `25c44cdd1e93e39e62ad254d1c32624b6a4f99d4d119bd98bb81930db6d5270e`
   - s. 1 (2): `"The provisions of this Act, other than the provisions of sections referred to in subsection (3) of this
     section, shall come into operation on the date on which the Bill becomes an Act of Parliament."`
     Date of certification: `[Certified on 03rd of June, 2026]` (`2026-06-03`). s. 36 (1)-(3), (5)-(6) are not in s. 1 (3).
   - s. 36 (1) (First Schedule para 1 (2) (a), individuals): `"at the rate of – (i) 10%, prior to the date on which the
     provisions referred to in subsection (2) of section 1 come into operation; and (ii) 15%, with effect from the date
     on which the provisions referred to in subsection (2) of section 1 come into operation;"`
   - s. 36 (3) (First Schedule para 3 (2) (a), trusts): substitutes `"at the rate of 10%; and"` with
     `"at the rate of – (i) 10%, prior to the date on which the provisions referred to in subsection (2) of section 1 come
     into operation; and (ii) 30%, with effect from the date on which the provisions referred to in subsection (2) of
     section 1 come into operation; and"`.
   - s. 36 (5) (First Schedule para 5 (2) (a), unit trusts / mutual funds): 10 % prior to `2026-06-03`; 30 % from `2026-06-03`.
   - s. 36 (6) (First Schedule para 7 (2) (a), NGOs): 10 % prior to `2026-06-03`; 30 % from `2026-06-03`.
   - **Unamended by Act No. 11 of 2026**: First Schedule **para 3 (3)** (remains 10 %), First Schedule **para 6 (2) (a)**
     (charitable institutions, remains 10 %), **s. 57**, and **Third Schedule (f), (g), (h)**.

2. **Inland Revenue Act, No. 24 of 2017** (IRD consolidated text incorporating amendments up to 31 March 2025, dated
   30 June 2025):
   - URL: `https://www.ird.gov.lk/en/publications/acts_income%20tax_2017/ira_cons_act_-_2025_changes.pdf`
   - Held copy: `global/asiapac/lk/law/lk_ira_cons2025_ird_wb20260308.pdf`
   - SHA-256: `1f0c6f5844a53e4f87d5e69837c51d204a3a37b0659facc92cab7ab7bf67f46c`
   - s. 36 (1): `"A person's gain from the realisation of an asset or liability shall be the amount by which the sum of
     the consideration received for the asset or liability exceeds the cost of the asset or liability at the time of
     realisation."`
   - s. 57 (1): `"Subject to subsection (2), a trust shall be liable to tax separately from its beneficiaries, and –
     (a) a trust shall be taxed as an entity, except a trust of an incapacitated individual (not being a minor), which
     shall be taxed as though it were an individual; and (b) amounts derived and expenditure incurred by a trust or a
     trustee (other than as a bare agent or for an absolutely entitled beneficiary) shall be treated as derived or
     incurred by the trust and not any other person..."`
   - s. 57 (2): `"A beneficiary of a trust (instead of the trust) shall be liable to tax on the income of the trust to
     which that beneficiary is presently entitled for the relevant year of assessment..."`
   - s. 57 (3) (b): `"provisions of subsection (2) shall not apply to a trust to the extent that the trust's taxable
     income include a gain from the realisation of an investment asset."`
   - s. 57 (4): `"Assets owned and liabilities owed by a trust or a trustee (other than as a bare agent or for an
     absolutely entitled beneficiary) shall be treated as owned or owed by the trust and not any other person."`
   - First Schedule para 3 (1) (d): `"Subject to the provisions of subparagraph (2), the taxable income of a trust for a
     year of assessment to which subsection (1) of section 57 applies shall be taxed at the rate of – ... (d) 30 % with
     effect from April 1, 2023."`
   - First Schedule para 3 (2): `"Where a trust's taxable income includes gains from the realisation of investment assets,
     then – (a) those gains, shall be taxed to the trust at the rate of [10% prior to 2026-06-03 / 30% from 2026-06-03];
     and (b) only the remainder of the trust's taxable income shall be taxed at the rate referred to in subparagraph (1)."`
   - First Schedule para 3 (3) (unamended in 2026): `"Where a trust's taxable income (not otherwise covered by this
     paragraph) includes gains from the realisation of investment assets, those gains shall be taxed to the trust at the
     rate of 10%."`
   - First Schedule para 4 (4) (a): company gains from realisation of investment assets taxed at `30%`.
   - Third Schedule (f): resident individual de minimis (`<= Rs 50,000` single gain and `<= Rs 600,000` annual total).
   - Third Schedule (g): resident individual principal place of residence owned continuously 3 years (`>= 36` months)
     and lived in at least 2 of those 3 years (`>= 24` months).
   - Third Schedule (h): shares quoted on an official list of a stock exchange licensed by SEC Sri Lanka (exempt).

## Conditions audit
- Realisation date cutover (`2026-06-03`, Act No. 11 of 2026 s. 1 (2)): **modelled** (per-disposal `date`, else
  `trustCgt.date`, else `eventDate g` which defaults to `2026-07-01`).
- Entity trust taxed under s. 57 (1) -> First Schedule para 3 (2) (a) (`10 %` prior / `30 %` from `2026-06-03`): **modelled**.
- Trust taxable income not otherwise covered by para 3 (1)-(2) (including s. 57 (2)+(3)(b) presently-entitled-beneficiary
  trust whose only trust-level taxable income is investment-asset gain) -> First Schedule para 3 (3) (`10 %`): **input flag**
  (`trustType`/`para3Sub`/`trustCgt.schedule` = `"para3_3"` / `"3(3)"` / `"presentlyEntitled"`, or `presentlyEntitled: true`).
- Incapacitated-individual trust (not a minor, s. 57 (1) (a)) -> individual schedule para 1 (2) (a) (`10 %` / `15 %`): **input flag**.
- Bare trust / absolutely entitled beneficiary (s. 57 (1) (b), (4)) -> beneficiary schedule (`10 %`/`15 %` individual or
  `30 %` company): **input flag**.
- Unit trust / mutual fund (para 5 (2) (a), `10 %`/`30 %`), charitable institution (para 6 (2) (a), `10 %`), NGO
  (para 7 (2) (a), `10 %`/`30 %`): **input flag**.
- Third Schedule (f) de minimis (`<= 50,000` & annual `<= 600,000`) & (g) principal residence (`>= 36`m owned, `>= 24`m
  lived): **modelled** for resident `.incapacitated` / `.bareIndividual` trusts; excluded for entity trusts.
- Third Schedule (h) CSE-listed shares exemption: **modelled** (`.listedShares`, `listed: true`, or `cseListed: true`).
- Trust ordinary taxable income under First Schedule para 3 (1) (d) (`30 %`): **modelled** when `trustCgt.ordinaryIncome`
  or `trustOrdinaryIncome` > 0 on a s. 57 (1) entity trust.
- Non-resident trust / foreign-source situs rules (s. 73) and trust distributions to beneficiaries (s. 58): **not modelled**.

## Input keys (all optional; non-trust lines are completely untouched)
Top-level or inside `household`:
- `"taxpayer"`: `"trust"` | `"trustPara3_2"` | `"trustPara3_3"` | `"presentlyEntitledTrust"` | `"incapacitatedTrust"` |
  `"bareTrust"` | `"unitTrust"` | `"mutualFund"` | `"charitableInstitution"` | `"charity"` | `"ngo"`
- `"trustType"` / `"trustSchedule"` / `"para3Sub"`: `"para3_2"` | `"3(2)(a)"` | `"ordinary"` | `"entity"` |
  `"para3_3"` | `"3(3)"` | `"presentlyEntitled"` | `"otherTrust"` | `"incapacitated"` | `"bare"` | `"bareAgent"` |
  `"absolutelyEntitled"` | `"unitTrust"` | `"mutualFund"` | `"charity"` | `"charitable"` | `"charitableInstitution"` | `"ngo"`
- `"presentlyEntitled"`: `Bool` (selects para 3 (3) 10 % when `true`)
- `"incapacitatedTrust"`: `Bool` (selects s. 57 (1) (a) individual schedule when `true`)
- `"bareTrust"`: `Bool` (selects s. 57 (1) (b) beneficiary schedule when `true`)
- `"trustCgt"`: JSON object with optional fields:
  - `"schedule"` / `"trustType"` / `"para3Sub"`: string selector as above
  - `"gain"` / `"capitalGains"` / `"investmentAssetGain"`: integer gain in LKR (if absent, reads `disposals`, else
    `household.adults[].capitalGains`, else `household.capitalGains`)
  - `"date"`: `"YYYY-MM-DD"` realisation date (default `eventDate g` = `"2026-07-01"`)
  - `"ordinaryIncome"`: trust ordinary taxable income in LKR (para 3 (1) (d) 30 %)
  - `"resident"`: `Bool` (default `true`; gates Third Schedule (f) and (g) for individual-taxed trusts)
  - `"listedShares"` / `"cseListed"`: `Bool` (Third Schedule (h) exemption)
  - `"principalResidence"`: `Bool`, `"ownedMonths"`: `Nat`, `"livedMonths"`: `Nat` (Third Schedule (g))
  - `"beneficiaryType"`: `"individual"` (default) | `"company"` (for bare trusts)
  - `"annualTotalGains"`: integer total investment-asset gains for the year (for Third Schedule (f) Rs 600,000 cap)
-/

namespace LkGlobal.Y2026.Req53TrustCgt
open TaxKernel TaxKernel.Global

/-- Commencement date of IRA (Amendment) Act, No. 11 of 2026 s. 36 (certified 3 June 2026, s. 1 (2)). -/
def commencementDate : String := "2026-06-03"

/-- L057 (reviewer D16 2026-12-12): the 1.x PIT's capital-gains surtax line (`gainsInvestmentAssets10`; kernel K10
`legacySurtaxId`, set by `legacyCharges`, the only maker of that text in this model); `aggregateGainCharges` picks it
by this id, not by its tax text (`#guard`s in Main.lean). -/
def gainsSurtaxId : ChargeId := legacySurtaxId "gainsInvestmentAssets10"

/-- Third Schedule (f) thresholds for resident individuals / incapacitated-individual trusts (LKR). -/
def deMinimisSingleGain : Int := 50000
def deMinimisAnnualTotal : Int := 600000

/-- Statutory CGT rate schedule category under IRA 2017 s. 57 and First Schedule paras 1, 3, 4, 5, 6, 7. -/
inductive TrustSchedule where
  | para3_2        -- s. 57 (1) entity trust: First Schedule para 3 (2) (a) (10 % prior / 30 % from 2026-06-03)
  | para3_3        -- trust gain not otherwise covered by para 3 (e.g. s. 57 (2)+(3)(b)): First Schedule para 3 (3) (10 %)
  | incapacitated  -- s. 57 (1) (a) incapacitated individual (not minor): para 1 (2) (a) (10 % prior / 15 % from 2026-06-03)
  | bareIndividual -- s. 57 (1) (b), (4) bare trust for individual beneficiary: para 1 (2) (a) (10 % / 15 %)
  | bareCompany    -- s. 57 (1) (b), (4) bare trust for corporate beneficiary: para 4 (4) (a) (30 %)
  | unitTrust      -- s. 59 unit trust / mutual fund: para 5 (2) (a) (10 % prior / 30 % from 2026-06-03)
  | charitable     -- charitable institution: para 6 (2) (a) (10 %, unamended in 2026)
  | ngo            -- non-governmental organisation: para 7 (2) (a) (10 % prior / 30 % from 2026-06-03)
  deriving Repr, DecidableEq, Inhabited, BEq

def trustTaxpayerTags : List String :=
  ["trust", "trustPara3_2", "trustPara3_3", "presentlyEntitledTrust", "incapacitatedTrust",
   "bareTrust", "unitTrust", "mutualFund", "charitableInstitution", "charity", "ngo"]

/-- Extract optional `trustCgt` object from top-level raw JSON or `household` raw JSON. -/
def trustObj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«trustCgt».name with
  | .ok j@(.obj _) => j
  | _ =>
    match g.household.raw.getObjVal? TaxKernel.K.«trustCgt».name with
    | .ok j@(.obj _) => j
    | _ => Lean.Json.null

def hasTrustObj (g : CanonGlobal) : Bool :=
  match trustObj g with
  | .obj _ => true
  | _ => false

def firstNonEmpty (xs : List String) : String :=
  xs.find? (fun s => s != "") |>.getD ""

/-- Read a string field from `trustCgt`, then top-level `g.raw`, then `g.household.raw`. -/
def readStr (g : CanonGlobal) (keys : List String) : String :=
  let obj := trustObj g
  let vals := keys.flatMap fun k => [strField obj k, strField g.raw k, strField g.household.raw k]
  firstNonEmpty vals

/-- Read a boolean flag from `trustCgt`, top-level `g.raw`, or `g.household.raw`. -/
def readBoolAny (g : CanonGlobal) (k : String) : Bool :=
  let obj := trustObj g
  boolField obj k false || boolField g.raw k false || boolField g.household.raw k false

def readResident (g : CanonGlobal) : Bool :=
  let obj := trustObj g
  match obj.getObjVal? TaxKernel.K.«resident».name with
  | .ok (.bool b) => b
  | _ =>
    match g.raw.getObjVal? TaxKernel.K.«resident».name with
    | .ok (.bool b) => b
    | _ => TaxKernel.K.«resident».bool g.household.raw true

/-- True iff the input line explicitly requests a Sri Lankan trust / Schedule 1 para 3, 5, 6, 7 CGT computation. -/
def isTrustLine (g : CanonGlobal) : Bool :=
  let tp1 := TaxKernel.K.«taxpayer».str g.raw
  let tp2 := TaxKernel.K.«taxpayer».str g.household.raw
  let sel := readStr g ["schedule", "trustType", "trustSchedule", "para3Sub"]
  hasTrustObj g
    || trustTaxpayerTags.contains tp1
    || trustTaxpayerTags.contains tp2
    || sel != ""
    || readBoolAny g "presentlyEntitled"
    || readBoolAny g "incapacitatedTrust"
    || readBoolAny g "bareTrust"

/-- Resolve the statutory `TrustSchedule` from input keys. -/
def resolveSchedule (g : CanonGlobal) : TrustSchedule :=
  let ben := readStr g ["beneficiaryType"]
  let sel := firstNonEmpty [
    readStr g ["schedule", "trustType", "trustSchedule", "para3Sub"],
    TaxKernel.K.«taxpayer».str g.raw,
    TaxKernel.K.«taxpayer».str g.household.raw
  ]
  if readBoolAny g "bareTrust" || ["bare", "bareAgent", "absolutelyEntitled", "bareTrust"].contains sel then
    if ben == "company" || ben == "corporate" then .bareCompany else .bareIndividual
  else if readBoolAny g "incapacitatedTrust" || ["incapacitated", "incapacitatedTrust", "s57_1_a"].contains sel then
    .incapacitated
  else if readBoolAny g "presentlyEntitled"
      || ["para3_3", "3(3)", "para3(3)", "presentlyEntitled", "presentlyEntitledTrust", "otherTrust", "trustPara3_3"].contains sel then
    .para3_3
  else if ["unitTrust", "mutualFund", "para5_2"].contains sel then
    .unitTrust
  else if ["charity", "charitable", "charitableInstitution", "para6_2"].contains sel then
    .charitable
  else if ["ngo", "nonGovernmentalOrganisation", "para7_2"].contains sel then
    .ngo
  else
    .para3_2

/-- Statutory investment-asset CGT rate in basis points for a given `TrustSchedule` and realisation date. -/
def rateBp (sched : TrustSchedule) (date : String) : Int :=
  let pre := date < commencementDate
  match sched with
  | .para3_2        => if pre then 1000 else 3000
  | .para3_3        => 1000
  | .incapacitated  => if pre then 1000 else 1500
  | .bareIndividual => if pre then 1000 else 1500
  | .bareCompany    => 3000
  | .unitTrust      => if pre then 1000 else 3000
  | .charitable     => 1000
  | .ngo            => if pre then 1000 else 3000

/-- Whether Third Schedule (f) and (g) individual exemptions apply to this trust schedule. -/
def eligibleForIndividualExemptions (sched : TrustSchedule) : Bool :=
  sched == .incapacitated || sched == .bareIndividual

def ratePctLabel (r : Int) : String :=
  if r == 3000 then "30 %"
  else if r == 1500 then "15 %"
  else if r == 1000 then "10 %"
  else "0 %"

def chargeName (sched : TrustSchedule) (r : Int) : String :=
  let pct := ratePctLabel r
  match sched with
  | .para3_2        => s!"Capital gains tax, trust para 3 (2) (a) ({pct})"
  | .para3_3        => s!"Capital gains tax, trust para 3 (3) ({pct})"
  | .incapacitated  => s!"Capital gains tax, incapacitated-individual trust ({pct})"
  | .bareIndividual => s!"Capital gains tax, bare trust (individual beneficiary, {pct})"
  | .bareCompany    => s!"Capital gains tax, bare trust (company beneficiary, {pct})"
  | .unitTrust      => s!"Capital gains tax, unit trust / mutual fund ({pct})"
  | .charitable     => s!"Capital gains tax, charitable institution ({pct})"
  | .ngo            => s!"Capital gains tax, NGO ({pct})"

def statuteCite (sched : TrustSchedule) (date : String) : String :=
  let pre := date < commencementDate
  match sched with
  | .para3_2 =>
    if pre then "IRA 2017 ss. 36, 37, 57 (1); First Schedule para 3 (2) (a) (i) (10 % before 2026-06-03)"
    else "IRA 2017 ss. 36, 37, 57 (1); First Schedule para 3 (2) (a) (ii) as amended by IRA (Amendment) Act No. 11 of 2026 ss. 1 (2), 36 (3) (30 % from 2026-06-03)"
  | .para3_3 =>
    "IRA 2017 ss. 36, 37, 57 (2), 57 (3) (b); First Schedule para 3 (3) (unamended by Act No. 11 of 2026: 10 % on trust investment-asset gains not otherwise covered by para 3)"
  | .incapacitated =>
    if pre then "IRA 2017 ss. 36, 37, 57 (1) (a); First Schedule para 1 (2) (a) (i) (10 % before 2026-06-03)"
    else "IRA 2017 ss. 36, 37, 57 (1) (a); First Schedule para 1 (2) (a) (ii) as amended by IRA (Amendment) Act No. 11 of 2026 s. 36 (1) (15 % from 2026-06-03)"
  | .bareIndividual =>
    if pre then "IRA 2017 ss. 36, 37, 57 (1) (b), 57 (4); First Schedule para 1 (2) (a) (i) (10 % before 2026-06-03)"
    else "IRA 2017 ss. 36, 37, 57 (1) (b), 57 (4); First Schedule para 1 (2) (a) (ii) as amended by IRA (Amendment) Act No. 11 of 2026 s. 36 (1) (15 % from 2026-06-03)"
  | .bareCompany =>
    "IRA 2017 ss. 36, 37, 57 (1) (b), 57 (4); First Schedule para 4 (4) (a) (30 % company investment-asset gain rate)"
  | .unitTrust =>
    if pre then "IRA 2017 ss. 36, 37, 59; First Schedule para 5 (2) (a) (i) (10 % before 2026-06-03)"
    else "IRA 2017 ss. 36, 37, 59; First Schedule para 5 (2) (a) (ii) as amended by IRA (Amendment) Act No. 11 of 2026 s. 36 (5) (30 % from 2026-06-03)"
  | .charitable =>
    "IRA 2017 ss. 36, 37; First Schedule para 6 (2) (a) (unamended by Act No. 11 of 2026: 10 %)"
  | .ngo =>
    if pre then "IRA 2017 ss. 36, 37; First Schedule para 7 (2) (a) (i) (10 % before 2026-06-03)"
    else "IRA 2017 ss. 36, 37; First Schedule para 7 (2) (a) (ii) as amended by IRA (Amendment) Act No. 11 of 2026 s. 36 (6) (30 % from 2026-06-03)"

/-- Default realisation date for a trust line (`trustCgt.date`, else `g.raw.date` / `eventDate g`). -/
def lineDate (g : CanonGlobal) : String :=
  let td := TaxKernel.K.«date».str (trustObj g)
  if td != "" then td else eventDate g

/-- Sum `adults[].capitalGains` directly from raw JSON (supports inputs that place `capitalGains` on adult records). -/
def adultsCapitalGains (g : CanonGlobal) : Int :=
  let arr := TaxKernel.K.«adults».arr g.household.raw
  isum (arr.toList.map fun a => pos (TaxKernel.K.«capitalGains».int a 0))

/-- Explicit gain on `trustCgt` object (`gain`, `capitalGains`, or `investmentAssetGain`). -/
def explicitTrustGain (g : CanonGlobal) : Int :=
  let obj := trustObj g
  let g1 := TaxKernel.K.«gain».int obj (-1)
  if g1 >= 0 then g1 else
  let g2 := TaxKernel.K.«capitalGains».int obj (-1)
  if g2 >= 0 then g2 else
  let g3 := TaxKernel.K.«investmentAssetGain».int obj (-1)
  if g3 >= 0 then g3 else 0

/-- Whether a disposal is an investment asset under IRA 2017 s. 195 (includes crypto-assets as financial assets). -/
def isInvestmentAssetDisposal (d : Disposal) (item : Lean.Json) : Bool :=
  [.realEstate, .land, .home, .unlistedShares, .listedShares, .bonds].contains d.kind
    || TaxKernel.K.«kind».str item == "crypto"

/-- Third Schedule (h): quoted shares on a SEC-licensed Sri Lankan stock exchange are exempt for all persons. -/
def isListedExempt (d : Disposal) (item : Lean.Json) : Bool :=
  d.kind == .listedShares || d.listed || TaxKernel.K.«cseListed».bool item false

/-- Third Schedule (g): principal place of residence owned >= 36 months and lived in >= 24 months (resident individual). -/
def isPrincipalResExempt (sched : TrustSchedule) (resident : Bool) (d : Disposal) (item : Lean.Json) : Bool :=
  if !eligibleForIndividualExemptions sched || !resident then false
  else
    let isHome := d.kind == .home || d.mainHome || TaxKernel.K.«principalResidence».bool item false
    let ownedM := if d.heldMonths > 0 then d.heldMonths else (TaxKernel.K.«ownedMonths».nat item 0)
    let livedM :=
      let lm := TaxKernel.K.«livedMonths».int item (-1)
      if lm >= 0 then lm.toNat else ownedM
    isHome && ownedM >= 36 && livedM >= 24

/-- Third Schedule (f): single gain <= Rs 50,000 and annual total investment-asset gains <= Rs 600,000 (resident individual). -/
def isDeMinimisExempt (sched : TrustSchedule) (resident : Bool) (gain annualTotal : Int) : Bool :=
  eligibleForIndividualExemptions sched && resident && gain > 0 && gain ≤ deMinimisSingleGain && annualTotal ≤ deMinimisAnnualTotal

/-- Compute disposal-level trust CGT charges when `g.disposals` is non-empty. -/
def disposalCharges (g : CanonGlobal) (sched : TrustSchedule) : List Charge :=
  let res := readResident g
  let rawItems := TaxKernel.K.«disposals».arr g.raw
  let indexed := g.disposals.zipIdx.filter fun (d, k) =>
    isInvestmentAssetDisposal d (rawItems.getD k Lean.Json.null)
  let annualTotal :=
    let expl := TaxKernel.K.«annualTotalGains».int (trustObj g) (-1)
    if expl >= 0 then expl else isum (indexed.map fun (d, _) => pos d.gain)
  indexed.map fun (d, k) =>
    let item := rawItems.getD k Lean.Json.null
    let itemDate := TaxKernel.K.«date».str item
    let dt := if itemDate != "" then itemDate else lineDate g
    let baseGain := pos d.gain
    if isListedExempt d item then
      charge .pit "Capital gains tax, trust (exempt CSE-listed shares)" baseGain (fun _ => 0) (fun _ => 0)
        (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (chargeId := some LkGlobal.ChargeIds.CapitalGainsTax)
        (statute := "IRA 2017 Third Schedule (h): gain from realisation of shares quoted on an official list of a stock exchange licensed by the SEC Sri Lanka is exempt")
    else if isPrincipalResExempt sched res d item then
      charge .pit "Capital gains tax, trust (exempt principal place of residence)" baseGain (fun _ => 0) (fun _ => 0)
        (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (chargeId := some LkGlobal.ChargeIds.CapitalGainsTax)
        (statute := "IRA 2017 s. 57 (1) (a)/(b), Third Schedule (g): principal place of residence owned >= 3 years and lived in >= 2 years is exempt")
    else if isDeMinimisExempt sched res baseGain annualTotal then
      charge .pit "Capital gains tax, trust (Third Schedule (f) de minimis exempt)" baseGain (fun _ => 0) (fun _ => 0)
        (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (chargeId := some LkGlobal.ChargeIds.CapitalGainsTax)
        (statute := "IRA 2017 s. 57 (1) (a)/(b), Third Schedule (f): resident individual gain <= Rs 50,000 and annual total <= Rs 600,000 is exempt")
    else
      let r := rateBp sched dt
      charge .pit (chargeName sched r) d.gain pos (fun b => divR .down (r * b) BP)
        (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central)
        (statute := statuteCite sched dt)

/-- Compute aggregate trust CGT charge (from `trustCgt.gain`, `adults[].capitalGains`, or `household.capitalGains`). -/
def aggregateGainCharges (g : CanonGlobal) (sched : TrustSchedule) (prev : List Charge) : List Charge :=
  let obj := trustObj g
  let res := readResident g
  let dt := lineDate g
  let explGain := explicitTrustGain g
  let adultGain := adultsCapitalGains g
  let hhGain := pos g.household.capitalGains
  let (gain, fromHouseholdField) :=
    if explGain > 0 then (explGain, false)
    else if adultGain > 0 then (adultGain, false)
    else if hhGain > 0 then (hhGain, true)
    else (0, false)
  if gain ≤ 0 then [] else
  let listed := TaxKernel.K.«listedShares».bool obj false || TaxKernel.K.«cseListed».bool obj false
  let pr := TaxKernel.K.«principalResidence».bool obj false
  let ownedM := (TaxKernel.K.«ownedMonths».nat obj 0)
  let livedM :=
    let lm := TaxKernel.K.«livedMonths».int obj (-1)
    if lm >= 0 then lm.toNat else ownedM
  let annualTotal :=
    let atot := TaxKernel.K.«annualTotalGains».int obj (-1)
    if atot >= 0 then atot else gain
  let (relieved, r, name, cite) :=
    if listed then
      (0, 0, "Capital gains tax, trust (exempt CSE-listed shares)",
       "IRA 2017 Third Schedule (h): gain from realisation of shares quoted on an official list of a stock exchange licensed by the SEC Sri Lanka is exempt")
    else if eligibleForIndividualExemptions sched && res && pr && ownedM >= 36 && livedM >= 24 then
      (0, 0, "Capital gains tax, trust (exempt principal place of residence)",
       "IRA 2017 s. 57 (1) (a)/(b), Third Schedule (g): principal place of residence owned >= 3 years and lived in >= 2 years is exempt")
    else if isDeMinimisExempt sched res gain annualTotal then
      (0, 0, "Capital gains tax, trust (Third Schedule (f) de minimis exempt)",
       "IRA 2017 s. 57 (1) (a)/(b), Third Schedule (f): resident individual gain <= Rs 50,000 and annual total <= Rs 600,000 is exempt")
    else
      let rb := rateBp sched dt
      (gain, rb, chargeName sched rb, statuteCite sched dt)
  -- If gain was read from `household.capitalGains`, `Pit.k26` already booked `gainsInvestmentAssets10` in `prev`:
  -- credit that amount so total 1100 tax equals the exact trust schedule figure without double-counting.
  let alreadyBooked :=
    if fromHouseholdField then
      isum ((prev.filter fun c => c.isId gainsSurtaxId).map (·.due))
    else 0
  let grossTax := divR .down (r * relieved) BP
  let useRefundable := alreadyBooked > grossTax
  [charge .pit name gain (fun _ => relieved) (fun b => divR .down (r * b) BP)
    (credit := alreadyBooked) (refundable := useRefundable)
    (event := "trustCapitalGains") (level := .central) (statute := cite) (chargeId := some LkGlobal.ChargeIds.CapitalGainsTax)]

/-- Optional trust ordinary taxable income charge under First Schedule para 3 (1) (d) (30 %). -/
def ordinaryIncomeCharges (g : CanonGlobal) (sched : TrustSchedule) : List Charge :=
  let obj := trustObj g
  let ord :=
    let o1 := TaxKernel.K.«ordinaryIncome».int obj 0
    if o1 > 0 then o1 else max (TaxKernel.K.«trustOrdinaryIncome».int g.raw 0) (TaxKernel.K.«trustOrdinaryIncome».int g.household.raw 0)
  if ord ≤ 0 then [] else
  match sched with
  | .para3_2 =>
    [charge .pit "Income tax, trust ordinary taxable income (30 %)" ord pos (fun b => divR .down (3000 * b) BP)
      (event := "trustOrdinaryIncome") (level := .central)
      (statute := "IRA 2017 s. 57 (1); First Schedule para 3 (1) (d) (30 % with effect from 1 April 2023, unamended in 2026)")]
  | .para3_3 =>
    [charge .pit "Income tax, trust ordinary income (presently entitled beneficiaries)" ord (fun _ => 0) (fun _ => 0)
      (event := "trustOrdinaryIncome") (level := .central)
      (statute := "IRA 2017 s. 57 (2): beneficiary (not trust) is liable to tax on trust income to which beneficiary is presently entitled")]
  | _ => []

/-- All trust charges for a 2026 trust line. -/
def trustCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let sched := resolveSchedule g
  let cgt :=
    if !g.disposals.isEmpty then disposalCharges g sched
    else aggregateGainCharges g sched prev
  cgt ++ ordinaryIncomeCharges g sched

/-- Non-trust capital gains family: delegates verbatim to `Y2026.Pit.gains26` when the line is not a trust line. -/
def individualGainsFamily : Family :=
  { LkGlobal.Y2026.Pit.gains26 with
    run := fun args g prev =>
      if g.entity == .company || isTrustLine g then []
      else LkGlobal.Y2026.Pit.gains26.run args g prev }

/-- Dedicated 2026 trust capital gains tax family (First Schedule para 3 (2) (a) vs para 3 (3), s. 57, paras 5-7). -/
def family : Family :=
  { name := "1100 trust capital gains tax (First Schedule para 3)",
    covers := [.pit],
    run := fun _ g prev =>
      if g.year != 2026 || g.entity == .company || !isTrustLine g then []
      else trustCharges g prev }

def capitalFamilies : List Family := [individualGainsFamily, family]

def unsupported (g : CanonGlobal) : List String :=
  if g.year == 2026 && g.entity != .company && isTrustLine g then
    let sched := resolveSchedule g
    match sched with
    | .para3_2 =>
      ["1100 trust: investment-asset gains taxed at First Schedule para 3 (2) (a) (10 % before 2026-06-03; 30 % from 2026-06-03, Act No. 11 of 2026 s. 36 (3)); unamended para 3 (3) states 10 % for trust investment-asset gains not otherwise covered by para 3 (selectable via trustType/para3Sub = para3_3)"]
    | .para3_3 =>
      ["1100 trust: investment-asset gains taxed at unamended First Schedule para 3 (3) (10 %); First Schedule para 3 (2) (a) as amended by Act No. 11 of 2026 s. 36 (3) states 30 % from 2026-06-03 for s. 57 (1) trusts"]
    | _ => []
  else []

/-! ## Unit tests (`#guard`) verifying statutory figures for YA 2026/27 -/

-- Rate cutover on 2026-06-03 (Act No. 11 of 2026 s. 1 (2), s. 36)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rateBp .para3_2 "2026-06-02" == 1000
#guard rateBp .para3_2 "2026-06-03" == 3000
#guard rateBp .para3_2 "2026-07-01" == 3000
-- Unamended para 3 (3) stays at 10 % both before and from 2026-06-03
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rateBp .para3_3 "2026-06-02" == 1000
#guard rateBp .para3_3 "2026-06-03" == 1000
#guard rateBp .para3_3 "2026-07-01" == 1000
-- Incapacitated-individual trust (s. 57 (1) (a)) & bare trust (individual): 10 % -> 15 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rateBp .incapacitated "2026-06-02" == 1000
#guard rateBp .incapacitated "2026-06-03" == 1500
#guard rateBp .bareIndividual "2026-06-03" == 1500
#guard rateBp .bareCompany "2026-06-03" == 3000
-- Unit trust / mutual fund (para 5 (2) (a)), charitable (para 6 (2) (a)), NGO (para 7 (2) (a))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rateBp .unitTrust "2026-06-02" == 1000 && rateBp .unitTrust "2026-06-03" == 3000
#guard rateBp .charitable "2026-06-03" == 1000
#guard rateBp .ngo "2026-06-02" == 1000 && rateBp .ngo "2026-06-03" == 3000

-- LKR 10,000,000 gain on 2026-07-01: para 3 (2) (a) = 3,000,000 vs para 3 (3) = 1,000,000 (spread 2,000,000)
private def mkTrustDisposal (tp : String) (dt : String := "2026-07-01") : CanonGlobal :=
  let raw := Lean.Json.mkObj [("taxpayer", tp), ("date", dt)]
  { id := "t", year := 2026, raw := raw, household := { id := "t", year := 2026 },
    disposals := [{ kind := .land, proceeds := 15000000, cost := 5000000 }] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTrustDisposal "trust") []).map (·.due) == [3000000]
#guard (family.run [] (mkTrustDisposal "trust" "2026-06-02") []).map (·.due) == [1000000]
#guard (family.run [] (mkTrustDisposal "trustPara3_3") []).map (·.due) == [1000000]
#guard (family.run [] (mkTrustDisposal "incapacitatedTrust") []).map (·.due) == [1500000]
#guard (family.run [] (mkTrustDisposal "charitableInstitution") []).map (·.due) == [1000000]

-- Bare non-trust line produces no trust charge
private def mkBareNonTrust : CanonGlobal :=
  { id := "ind", year := 2026, household := { id := "ind", year := 2026 },
    disposals := [{ kind := .land, proceeds := 15000000, cost := 5000000 }] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] mkBareNonTrust []).isEmpty

-- Adults[].capitalGains = 10,000,000 with trustType para3_2 vs para3_3
private def mkAdultGainTrust (sel : String) : CanonGlobal :=
  let hhRaw := Lean.Json.mkObj [
    ("id", "LK_trcgt"),
    ("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", 45), ("wages", 0), ("capitalGains", 10000000)]])
  ]
  let raw := Lean.Json.mkObj [("trustType", sel)]
  { id := "LK_trcgt", year := 2026, raw := raw, household := { id := "LK_trcgt", year := 2026, raw := hhRaw } }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkAdultGainTrust "para3_2") []).map (·.due) == [3000000]
#guard (family.run [] (mkAdultGainTrust "para3_3") []).map (·.due) == [1000000]
#guard (family.run [] (mkAdultGainTrust "incapacitated") []).map (·.due) == [1500000]

-- Third Schedule (h) listed shares exempt (0) even for para 3 (2) (a) trust
private def mkListedSharesTrust : CanonGlobal :=
  { id := "ls", year := 2026, raw := Lean.Json.mkObj [("taxpayer", "trust")],
    household := { id := "ls", year := 2026 },
    disposals := [{ kind := .listedShares, proceeds := 15000000, cost := 5000000 }] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] mkListedSharesTrust []).map (·.due) == [0]

-- Third Schedule (f) de minimis: applies to incapacitated trust (<= 50k), NOT to entity trust para 3 (2) (a)
private def mkDeMinimis (tp : String) : CanonGlobal :=
  { id := "dm", year := 2026, raw := Lean.Json.mkObj [("taxpayer", tp)],
    household := { id := "dm", year := 2026 },
    disposals := [{ kind := .unlistedShares, proceeds := 150000, cost := 100000 }] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkDeMinimis "incapacitatedTrust") []).map (·.due) == [0]
#guard (family.run [] (mkDeMinimis "trust") []).map (·.due) == [15000]

end LkGlobal.Y2026.Req53TrustCgt

-- B6 statute tests: begin (rupees; expected values from the anchored limits (LkGlobal/Anchors.lean) and the quoted provision; not the model's output)
/- Inland Revenue Act Third Schedule (f): a resident individual's gain on an investment asset is exempt when the single
   gain is at most Rs 50 000 and the year's total of such gains at most Rs 600 000 (bare trust for an individual).
   (50 000, 600 000) exempt; (50 001, 600 000) not; (50 000, 600 001) not; non-resident not; entity trust (para 3 (2)) not. -/
-- provenance: statute (IRA Third Schedule (f) Rs 50 000 / Rs 600 000, via anchors anchor_LkGlobal_Y2026_Req53TrustCgt_deMinimisSingleGain / _deMinimisAnnualTotal)
#guard LkGlobal.Y2026.Req53TrustCgt.isDeMinimisExempt .bareIndividual true 50000 600000 == true
#guard LkGlobal.Y2026.Req53TrustCgt.isDeMinimisExempt .bareIndividual true 50001 600000 == false
#guard LkGlobal.Y2026.Req53TrustCgt.isDeMinimisExempt .bareIndividual true 50000 600001 == false
#guard LkGlobal.Y2026.Req53TrustCgt.isDeMinimisExempt .bareIndividual false 50000 600000 == false
#guard LkGlobal.Y2026.Req53TrustCgt.isDeMinimisExempt .para3_2 true 50000 600000 == false
-- B6 statute tests: end
