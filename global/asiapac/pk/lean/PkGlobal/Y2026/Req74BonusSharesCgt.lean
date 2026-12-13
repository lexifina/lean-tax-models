import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Pakistan (TY 2026): Bonus shares capital gains tax cost basis rule
(ITO 2001 ss. 37A, 236Z; First Schedule Part I Division VII; Tenth Schedule Rule 1;
Income Tax Rules 2002 rr. 13L(1)(d)(iii), 13P(q)(ii))

## Official statutory sources (federal Pakistan, tax year 2026)
1. **Income Tax Ordinance, 2001 (Amended up to 30.06.2026, carrying Finance Act 2026)**
   - Held official copy: `exchange/law/PK/pk_ito_20260630_adj35.pdf`
   - Official FBR URL: `https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf`
   - Version date: `2026-06-30`
   - SHA-256: `1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b`
   - Operative quotes:
     - **ss. 236M & 236N**: Omitted by Finance Act, 2018.
     - **s. 236Z(1)** (inserted by Finance Act, 2023; pp. 493–494):
       `"Notwithstanding anything contained in any law for the time being in force, every company, issuing bonus shares to the shareholders of the company, shall withhold ten percent of the bonus shares to be issued."`
     - **s. 236Z(2)**:
       `"Bonus shares withheld under sub-section (1) shall only be issued to a shareholder, if the company collects from the shareholder, tax equal to ten percent of the value of the bonus shares issued to the shareholder including bonus share withheld, determined on the basis of day-end price on the first day of closure of books in the case of listed company and the value as prescribed in case of other companies."`
     - **s. 236Z(6)–(7)** & **s. 168(3)(k)**:
       `"Issuance of bonus shares shall be deemed to be the income of the shareholder..."` /
       `"Tax paid under this section shall be final tax on the income of the shareholder of the company arising from issuing of bonus shares."`
     - **Tenth Schedule Rule 1**: tax required to be collected/deducted under the Ordinance is increased by 100% (10% -> 20% under s. 236Z) for persons not appearing on the Active Taxpayers' List (ATL); Rule 10 does not exclude s. 236Z.
     - **s. 37A & First Schedule Part I Division VII** (substituted by Finance Act, 2024; unchanged for equity shares in Finance Act, 2026):
       - Acquired on or after `2024-07-01`: `15%` for ATL persons on acquisition and disposal dates (non-ATL individuals/AOP: Division I slab rates, minimum `15%`).
       - Acquired `2022-07-01` to `2024-06-30`: holding period `<1 yr: 15%`, `1–2 yrs: 12.5%`, `2–3 yrs: 10%`, `3–4 yrs: 7.5%`, `4–5 yrs: 5%`, `5–6 yrs: 2.5%`, `>6 yrs: 0%`.
       - Acquired `2013-07-01` to `2022-06-30`: `12.5%`.
       - Acquired before `2013-07-01`: `0%`.

2. **Income Tax Rules, 2002 (Amended up to 15.09.2026)**
   - Official FBR URL: `https://download1.fbr.gov.pk/Docs/20269211394336470IncomeTaxRules2002.pdf`
   - Version date: `2026-09-15`
   - SHA-256: `6748584fa32da7e01160310c835b0404b43fc4d325d4687d156633f2440c5390`
   - Operative quotes:
     - **Rule 13L(1)(d)(iii)** (p. 17; para (iii) substituted by SRO 1956(I)/2022 dated 24.10.2022; not amended to reference s. 236Z):
       `"in case of bonus shares: (i) shall be ex-bonus price if tax has already been paid under section 236M; (ii) the value determined under section 236N, if tax is paid under section 236N; and (iii) shall be zero, in any other case."`
     - **Rule 13P(q)(ii)** (pp. 50–52; substituted by SRO 1956(I)/2022 dated 24.10.2022; not amended to reference s. 236Z):
       - Entitlement prior to 1 July 2014 or from 1 July 2018 onwards:
         `"Where bonus share entitlement is prior to the first day of July, 2014 or from the first day of July, 2018 onwards, the cost of such shares shall be computed by spreading the cost of old shares over the old shares plus the bonus shares taken together. This cost of a share shall be the same for the old shares and the new shares."`
       - Entitlement 1 July 2014 to 30 June 2018:
         `"From the first day of July, 2014 till the thirtieth day of June, 2018 for computation of capital gain tax, the cost of bonus shares shall be the price prevailing on first day of book closure (ex-bonus price). ... Similarly, the cost of old shares shall remain same before and after bonus shares are issued"`

## Provision conditions and modelling status
- Bonus-share CGT cost basis under Rule 13L(1)(d)(iii) (ex-bonus price only if tax paid under omitted ss. 236M/236N; zero in any other case, including s. 236Z): **modelled** (`basisRule = "13L"`, default).
- Bonus-share CGT cost basis under Rule 13P(q)(ii) (cost spreading for entitlement `< 2014-07-01` or `>= 2018-07-01`; ex-bonus price for `2014-07-01..2018-06-30`): **modelled** (`basisRule = "13P"`).
- Ex-bonus price step-up basis (for comparison when s. 236Z is treated on par with ss. 236M/236N): **modelled** (`basisRule = "exBonus"`).
- Section 37A / Division VII acquisition-date and holding-period rate schedule (TY 2026): **modelled**.
- Section 236Z 10% (ATL) / 20% (non-ATL, Tenth Schedule Rule 1) issuance final tax: **input flag** (`include236Z := true`, default `false`).
- ATL status on both acquisition and disposal dates: **input flag** (`atl` / `activeTaxpayer`, default `true`).
- Non-ATL Division I slab-rate floor (>15% for high-income non-ATL individuals): **not modelled** (reported in `unsupported`).
- NCCPL settlement / listed security exchange verification and capital-loss carry-forward under s. 37A(5): **not modelled** (reported in `unsupported`).

## Input keys read by this family
- Path 1 (structured): `bonusShareDisposals` array at root or under `household`, each object supporting:
  `proceeds`, `salePrice`, `sharesDisposed`, `bonusShares`, `exBonusValue`, `exBonusPrice`,
  `oldShares`, `oldCost`, `oldTotalCost`, `entitlementDate` / `acquired`, `disposalDate` / `date`,
  `taxPaidUnder` (`"236Z"` default, `"236M"`, `"236N"`, `"none"`),
  `basisRule` (`"13L"` default, `"13P"`, `"exBonus"`),
  `atl` / `activeTaxpayer` (Bool, default `true`),
  `include236Z` (Bool, default `false`).
- Path 2 (adult-level `capital_gains` scalar, used by example `PK_cgt13l`):
  `household.adults[i].capital_gains` (and optional override/bonus-share fields above on the adult,
  falling back to `household` and root).
-/

namespace PkGlobal.Y2026.Req74BonusSharesCgt
open TaxKernel TaxKernel.Global Lean

def familyName : String :=
  "1100 Bonus shares capital gains tax cost basis (ITO s. 37A, s. 236Z; ITR 2002 rr. 13L(1)(d)(iii), 13P(q)(ii))"

/-- The section under which tax on the bonus shares was paid (ITO 2001 ss. 236Z, 236M, 236N, or none). L057 (reviewer D4
2026-12-12): was a String compared with literals; a value outside the list is `other`, treated as none (as before). -/
inductive TaxPaidUnder where
  | s236Z | s236M | s236N | none_ | other (text : String)
  deriving Repr, BEq, Inhabited

def TaxPaidUnder.ofString : String → TaxPaidUnder
  | "236Z" => .s236Z | "236M" => .s236M | "236N" => .s236N | "none" => .none_ | s => .other s

/-- The cost-basis rule read (ITR 2002 r. 13L(1)(d)(iii), r. 13P(q)(ii), or the ex-bonus comparator). L057 (reviewer D4
2026-12-12): was a String; a value outside the list is `other`, read as r. 13L (the default branch, as before). -/
inductive BasisRule where
  | r13L | r13P | exBonus | other (text : String)
  deriving Repr, BEq, Inhabited

def BasisRule.ofString : String → BasisRule
  | "13L" => .r13L | "13P" => .r13P | "exBonus" => .exBonus | s => .other s

structure BonusDisposal where
  proceeds        : Int
  exBonusValue    : Int := 0
  sharesDisposed  : Int := 1
  bonusShares     : Int := 1
  oldShares       : Int := 0
  oldCost         : Int := 0
  entitlementDate : String := "2025-07-01"
  disposalDate    : String := "2026-06-30"
  taxPaidUnder    : TaxPaidUnder := .s236Z
  basisRule       : BasisRule := .r13L
  atl             : Bool := true
  include236Z     : Bool := false
  deriving Repr, BEq

private def firstInt (js : List Json) (keys : List String) : Option Int :=
  js.findSome? fun j =>
    keys.findSome? fun k =>
      match j.getObjVal? k with
      | .ok v =>
        match v.getInt? with
        | .ok n => some n
        | .error _ =>
          match v.getNum? with
          | .ok num => some (num.mantissa / (10 ^ num.exponent))
          | .error _ => none
      | .error _ => none

private def firstStr (js : List Json) (keys : List String) : Option String :=
  js.findSome? fun j =>
    keys.findSome? fun k =>
      match j.getObjValAs? String k with
      | .ok s => if s.isEmpty then none else some s
      | .error _ => none

private def firstBool (js : List Json) (keys : List String) : Option Bool :=
  js.findSome? fun j =>
    keys.findSome? fun k =>
      match j.getObjValAs? Bool k with
      | .ok b => some b
      | .error _ => none

/-- Parse ISO `YYYY-MM-DD` date into `(year, month, day)`. -/
def parseYmd (s : String) : Option (Nat × Nat × Nat) :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d =>
      if m ≥ 1 && m ≤ 12 && d ≥ 1 && d ≤ 31 then some (y, m, d) else none
    | _, _, _ => none
  | _ => none

/-- Complete holding years between `acq` and `disp` (ISO `YYYY-MM-DD`). -/
def holdingYears (acq disp : String) : Nat :=
  match parseYmd acq, parseYmd disp with
  | some (y1, m1, d1), some (y2, m2, d2) =>
    if y2 < y1 then 0
    else
      let diff := y2 - y1
      if m2 < m1 || (m2 == m1 && d2 < d1) then diff - 1 else diff
  | _, _ => 0

/--
Cost basis of disposed bonus shares under Income Tax Rules 2002:
- `basisRule == "13L"` (literal Rule 13L(1)(d)(iii)):
  - ex-bonus price if `taxPaidUnder` is `"236M"` or `"236N"`
  - `0` in any other case (including `"236Z"`, since rr. 13L/13P still cite omitted ss. 236M/236N)
- `basisRule == "13P"` (literal Rule 13P(q)(ii)):
  - ex-bonus price if entitlement date is within `2014-07-01..2018-06-30`
  - spread cost `oldCost * sharesDisposed / (oldShares + bonusShares)` if entitlement `< 2014-07-01` or `>= 2018-07-01`
- `basisRule == "exBonus"` (ex-bonus step-up counterfactual treating s. 236Z on par with ss. 236M/236N):
  - ex-bonus price if `taxPaidUnder` is `"236Z"`, `"236M"`, or `"236N"`, else `0`.
-/
def costBasis (d : BonusDisposal) : Int :=
  if d.basisRule == .r13P then
    if d.entitlementDate ≥ "2014-07-01" && d.entitlementDate ≤ "2018-06-30" then
      pos d.exBonusValue
    else
      let totalShares := pos d.oldShares + pos d.bonusShares
      if totalShares > 0 && d.oldCost > 0 && d.sharesDisposed > 0 then
        divR .halfUp (pos d.oldCost * pos d.sharesDisposed) totalShares
      else 0
  else if d.basisRule == .exBonus then
    if d.taxPaidUnder == .s236Z || d.taxPaidUnder == .s236M || d.taxPaidUnder == .s236N then
      pos d.exBonusValue
    else 0
  else
    -- Literal Rule 13L(1)(d)(iii) (default)
    if d.taxPaidUnder == .s236M || d.taxPaidUnder == .s236N then
      pos d.exBonusValue
    else 0

/--
ITO 2001 s. 37A, First Schedule Part I Division VII (TY 2026) rate in per-mille (1/1000):
- Acquired >= 2024-07-01: 150 (15%)
- Acquired 2022-07-01..2024-06-30: holding-period table 150/125/100/75/50/25/0
- Acquired 2013-07-01..2022-06-30: 125 (12.5%)
- Acquired < 2013-07-01: 0 (0%)
-/
def cgtRatePermille (entitlementDate disposalDate : String) : Int :=
  if entitlementDate ≥ "2024-07-01" then 150
  else if entitlementDate ≥ "2022-07-01" then
    match holdingYears entitlementDate disposalDate with
    | 0 => 150
    | 1 => 125
    | 2 => 100
    | 3 => 75
    | 4 => 50
    | 5 => 25
    | _ => 0
  else if entitlementDate ≥ "2013-07-01" then 125
  else 0

def cgtGain (d : BonusDisposal) : Int :=
  pos (pos d.proceeds - costBasis d)

def cgtDue (d : BonusDisposal) : Int :=
  divR .halfUp (cgtGain d * cgtRatePermille d.entitlementDate d.disposalDate) 1000

/-- ITO 2001 s. 236Z(1)–(2), (7) & Tenth Schedule Rule 1 final tax on issuance of bonus shares. -/
def tax236ZDue (d : BonusDisposal) : Int :=
  if d.include236Z && d.taxPaidUnder == .s236Z && d.exBonusValue > 0 then
    let ratePermille : Int := if d.atl then 100 else 200
    divR .halfUp (pos d.exBonusValue * ratePermille) 1000
  else 0

private def parseItem (item : Json) (fallbacks : List Json) (proceedsFallback : Int := 0) : BonusDisposal :=
  let srcs := item :: fallbacks
  let bonusShares := (firstInt srcs ["bonusShares", "sharesDisposed"]).getD 1
  let sharesDisposed := (firstInt srcs ["sharesDisposed", "bonusShares"]).getD bonusShares
  let proceeds :=
    match firstInt [item] ["proceeds"] with
    | some p => p
    | none =>
      match firstInt [item] ["salePrice"] with
      | some sp => sp * pos sharesDisposed
      | none => proceedsFallback
  let exBonusValue :=
    match firstInt srcs ["exBonusValue"] with
    | some v => v
    | none =>
      match firstInt srcs ["exBonusPrice"] with
      | some ep => ep * pos sharesDisposed
      | none => 0
  let oldShares := (firstInt srcs ["oldShares"]).getD 0
  let oldCost := (firstInt srcs ["oldCost", "oldTotalCost"]).getD 0
  let entitlementDate := (firstStr srcs ["entitlementDate", "acquired"]).getD "2025-07-01"
  let disposalDate := (firstStr srcs ["disposalDate", "date"]).getD "2026-06-30"
  let taxPaidUnder := TaxPaidUnder.ofString ((firstStr srcs ["taxPaidUnder"]).getD "236Z")
  let basisRule := BasisRule.ofString ((firstStr srcs ["basisRule"]).getD "13L")
  let atl := (firstBool srcs ["atl", "activeTaxpayer"]).getD true
  let include236Z := (firstBool srcs ["include236Z"]).getD false
  { proceeds, exBonusValue, sharesDisposed, bonusShares, oldShares, oldCost,
    entitlementDate, disposalDate, taxPaidUnder, basisRule, atl, include236Z }

/-- Collect bonus-share disposals from structured `bonusShareDisposals` or adult `capital_gains`. -/
def items (g : CanonGlobal) : List BonusDisposal :=
  if g.entity != .household then []
  else
    let hh := g.raw.getObjValD TaxKernel.K.«household».name
    let rootArr := (TaxKernel.K.«bonusShareDisposals».arr g.raw).toList
    let hhArr := (TaxKernel.K.«bonusShareDisposals».arr hh).toList
    let structured := rootArr ++ hhArr
    if !structured.isEmpty then
      structured.map fun j => parseItem j [hh, g.raw] 0
    else
      let adults := (TaxKernel.K.«adults».arr hh).toList
      adults.filterMap fun a =>
        match firstInt [a] ["capital_gains"] with
        | some cg =>
          if cg > 0 then some (parseItem a [hh, g.raw] cg)
          else none
        | none => none

private def cgtStatute (d : BonusDisposal) : String :=
  let basisCite :=
    if d.basisRule == .r13P then
      "ITR 2002 r. 13P(q)(ii) (FBR consolidation 15.09.2026 pp. 50-52: cost spread over old + bonus shares for entitlement < 2014-07-01 or >= 2018-07-01; ex-bonus price for 2014-07-01..2018-06-30)"
    else if d.basisRule == .exBonus then
      "ITR 2002 r. 13L(1)(d)(iii) ex-bonus price basis comparator (treating s. 236Z on par with omitted ss. 236M/236N)"
    else
      "ITR 2002 r. 13L(1)(d)(iii) (FBR consolidation 15.09.2026 p. 17: ex-bonus price only if tax paid under omitted ss. 236M/236N; zero in any other case, including ITO s. 236Z)"
  s!"ITO 2001 s. 37A, First Schedule Part I Division VII (FBR consolidation 30.06.2026, TY 2026); {basisCite}"

def charges (g : CanonGlobal) : List Charge :=
  (items g).flatMap fun d =>
    let basis := costBasis d
    let gain := cgtGain d
    let rateP := cgtRatePermille d.entitlementDate d.disposalDate
    let cgtCharge : Charge :=
      { oecd := .pit,
        tax := "Capital gains tax on bonus shares (ITO s. 37A; ITR 2002 rr. 13L/13P)",
        base := pos d.proceeds,
        relieved := gain,
        gross := divR .halfUp (gain * rateP) 1000,
        due := divR .halfUp (gain * rateP) 1000,
        statute := cgtStatute d }
    let t236Z := tax236ZDue d
    if t236Z > 0 then
      let zCharge : Charge :=
        { oecd := .pit,
          tax := "Final tax on issuance of bonus shares (ITO s. 236Z)",
          base := pos d.exBonusValue,
          relieved := pos d.exBonusValue,
          gross := t236Z,
          due := t236Z,
          statute := "ITO 2001 s. 236Z(1)-(2), (6)-(7) & Tenth Schedule Rule 1 (FBR consolidation 30.06.2026 pp. 493-494, TY 2026: 10% ATL / 20% non-ATL final tax on day-end ex-bonus value on first day of book closure)" }
      [cgtCharge, zCharge]
    else if basis ≥ 0 then
      [cgtCharge]
    else []

def family : Family :=
  { name := familyName,
    covers := [.pit],
    run := fun _ g _ => charges g }

def unsupported (g : CanonGlobal) : List String :=
  let ds := items g
  if ds.isEmpty then []
  else
    let nonAtl :=
      if ds.any (fun d => !d.atl && d.entitlementDate ≥ "2024-07-01") then
        ["ITO 2001 First Schedule Part I Division VII (non-ATL): Division I slab rates apply where higher than the 15% floor; only the 15% floor is computed here."]
      else []
    nonAtl ++
      ["ITO 2001 s. 37A, s. 236Z; ITR 2002 rr. 13L(1)(d)(iii), 13P(q)(ii): assumes listed equity bonus shares settled through NCCPL without unmodelled capital-loss carry-forward under s. 37A(5)."]

-- Self-contained unit checks (#guard)
private def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

private def dues (g : CanonGlobal) : List Int :=
  (family.run [] g []).map (·.due)

-- 1. Runnable example PK_cgt13l: adult capital_gains = 2,000,000; literal r. 13L under s. 236Z -> basis 0 -> 15% = 300,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"PK_cgt13l\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"PK_cgt13l\",\"country\":\"PK\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"capital_gains\":2000000}]}}") == [300000]

-- 2. Literal r. 13L with s. 236Z vs s. 236M on proceeds 2,000,000, exBonusValue 1,000,000:
--    s. 236Z -> basis 0 -> CGT 300,000; s. 236M -> basis 1,000,000 -> CGT 150,000 (PKR 150,000 difference)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t2\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t2\",\"adults\":[{\"age\":40}]},\"bonusShareDisposals\":[{\"proceeds\":2000000,\"exBonusValue\":1000000,\"taxPaidUnder\":\"236Z\",\"basisRule\":\"13L\",\"entitlementDate\":\"2025-07-01\",\"disposalDate\":\"2026-06-30\"}]}") == [300000]
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t3\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t3\",\"adults\":[{\"age\":40}]},\"bonusShareDisposals\":[{\"proceeds\":2000000,\"exBonusValue\":1000000,\"taxPaidUnder\":\"236M\",\"basisRule\":\"13L\",\"entitlementDate\":\"2025-07-01\",\"disposalDate\":\"2026-06-30\"}]}") == [150000]
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t4\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t4\",\"adults\":[{\"age\":40}]},\"bonusShareDisposals\":[{\"proceeds\":2000000,\"exBonusValue\":1000000,\"taxPaidUnder\":\"236Z\",\"basisRule\":\"exBonus\",\"entitlementDate\":\"2025-07-01\",\"disposalDate\":\"2026-06-30\"}]}") == [150000]

-- 3. Rule 13P(q)(ii) cost spreading post-2018-07-01 vs 2014-07-01..2018-06-30 ex-bonus price:
--    oldShares=1000, oldCost=1,000,000, bonusShares=200, sharesDisposed=200 -> spread basis = 166,667
--    proceeds=250,000 -> gain = 83,333 -> 15% = 12,500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t5\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t5\",\"adults\":[{\"age\":40}]},\"bonusShareDisposals\":[{\"proceeds\":250000,\"exBonusValue\":200000,\"oldShares\":1000,\"oldCost\":1000000,\"bonusShares\":200,\"sharesDisposed\":200,\"basisRule\":\"13P\",\"entitlementDate\":\"2025-07-01\",\"disposalDate\":\"2026-06-30\"}]}") == [12500]
--    2014-07-01..2018-06-30: ex-bonus basis 200,000 -> gain 50,000 -> 12.5% = 6,250
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t6\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t6\",\"adults\":[{\"age\":40}]},\"bonusShareDisposals\":[{\"proceeds\":250000,\"exBonusValue\":200000,\"oldShares\":1000,\"oldCost\":1000000,\"bonusShares\":200,\"sharesDisposed\":200,\"basisRule\":\"13P\",\"entitlementDate\":\"2016-01-15\",\"disposalDate\":\"2026-06-30\"}]}") == [6250]

-- 4. Optional s. 236Z issuance final tax (10% ATL / 20% non-ATL)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t7\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t7\",\"adults\":[{\"age\":40}]},\"bonusShareDisposals\":[{\"proceeds\":2000000,\"exBonusValue\":1000000,\"taxPaidUnder\":\"236Z\",\"basisRule\":\"13L\",\"include236Z\":true,\"atl\":true}]}") == [300000, 100000]
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t8\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t8\",\"adults\":[{\"age\":40}]},\"bonusShareDisposals\":[{\"proceeds\":2000000,\"exBonusValue\":1000000,\"taxPaidUnder\":\"236Z\",\"basisRule\":\"13L\",\"include236Z\":true,\"atl\":false}]}") == [300000, 200000]

-- 5. Holding-period schedule (2022-07-01..2024-06-30): 3 years held -> 7.5% on 1,000,000 = 75,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t9\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t9\",\"adults\":[{\"age\":40}]},\"bonusShareDisposals\":[{\"proceeds\":1000000,\"exBonusValue\":500000,\"taxPaidUnder\":\"236Z\",\"basisRule\":\"13L\",\"entitlementDate\":\"2023-01-15\",\"disposalDate\":\"2026-02-01\"}]}") == [75000]

-- 6. Ordinary households without bonusShareDisposals or adult capital_gains are untouched
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t10\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t10\",\"adults\":[{\"age\":40,\"wages\":2000000}]}}") == []
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t11\",\"country\":\"PK\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"t11\",\"capitalGains\":2000000,\"adults\":[{\"age\":40}]}}") == []
#guard dues (gl "{\"schema\":\"global/2.0\",\"id\":\"t12\",\"country\":\"PK\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []

end PkGlobal.Y2026.Req74BonusSharesCgt

-- B6 statute tests: begin (rupees, disposals on 30 June 2026 with no cost; expected values by arithmetic from the anchored rate table (PkGlobal/Anchors.lean); not the model's output)
/- ITO 2001 First Schedule Part I Division VII: securities acquired from 1 July 2024 15 %; acquired 1 July 2022 to 30 June
   2024 by holding period (3 to 4 years 7,5 %); 1 July 2013 to 30 June 2022 12,5 %; before 1 July 2013 0 %.
   gain 1 000 000: 150 000; 75 000; 125 000; 0. -/
-- provenance: statute (ITO 2001 First Schedule Part I Division VII, via anchor anchor_PkGlobal_Y2026_Req74BonusSharesCgt_cgtRatePermille)
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtDue { proceeds := 1000000, entitlementDate := "2025-07-01", disposalDate := "2026-06-30" } == 150000
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtDue { proceeds := 1000000, entitlementDate := "2023-01-01", disposalDate := "2026-06-30" } == 75000
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtDue { proceeds := 1000000, entitlementDate := "2014-01-01", disposalDate := "2026-06-30" } == 125000
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtDue { proceeds := 1000000, entitlementDate := "2013-06-30", disposalDate := "2026-06-30" } == 0
-- B6 statute tests: end
