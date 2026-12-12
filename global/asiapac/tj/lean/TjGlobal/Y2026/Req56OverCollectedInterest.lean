import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tajikistan 2026: Interest on over-collected tax refunds and credits (OECD 6000)

Tax year 2026 only.

## Statutory basis (2026)
- Tax Code of the Republic of Tajikistan (2022), official Tax Committee edition of 17 June 2026
  (incorporating amendments of 17 June 2026 Nos. 2283-2285; `https://andoz.tj/docs/kodex/TaxKodex.pdf`,
  held copy `tj_tc_20260617_tj.pdf`), Arts. 117(2),(6), 118(1)-(8), 123(1), 139(6),(10).
- Authentic Tajik text, Art. 118(6):
  "Ҳангоми муайян шудани далели барзиёд ситонидани андоз, мақомоти андоз дар бораи баҳисобгирӣ ва (ё)
  баргардонидани андози барзиёд ситонидашуда, инчунин фоизҳои ба манфиати (фоидаи) андозсупоранда
  ҳисобшуда бо тартиби муқаррарнамудаи қисмҳои 4-5 ҳамин модда қарор қабул мекунад."
  (Taxpayer-favour interest accrues on over-collected tax.)
- Official English translation of the Russian text (`Kodex_14_05_2025_Nav_ENG_en.pdf`), Art. 118(6):
  "interest accrued not in favor of the taxpayer" (diverges from the authentic Tajik text).
- Rate, Art. 139(6) (2026):
  "Фоизҳо барои ҳар рӯзи батаъхиргузорӣ дар ҳаҷми 0,04 фоиз дар ҳолатҳои зерин ҳисоб карда мешаванд: ...
  2) барои маблағи андози барзиёд пардохтшуда мутобиқи талаботи моддаи 117 Кодекси мазкур;
  3) барои маблағи андози барзиёд ситонидашудаи андозҳо мутобиқи муқаррароти моддаи 118 Кодекси мазкур."
  Exact rate: 0.04% per calendar day (`4 / 10000` per day; 14.60% per 365-day year).
- Exclusion, Art. 139(10):
  "Фоизҳо ҳисоб карда намешаванд: - нисбат ба фоизҳо ва маблағи ҷарима;"
  No interest accrues on penalty or interest amounts.

## Input keys (JSON, `schema: "global/2.0"`)
Read from `company.overCollectedRefund` when `entity == "company"` and present, otherwise from top-level
`overCollectedRefund`. Accepts either a single JSON object or an array of objects. Absent -> no charge.

Fields on each claim object:
- `principal` (Int, TJS): over-collected (Art. 118) or overpaid (Art. 117(6)) tax amount; `<= 0` is skipped.
- `penaltyAndInterestPortion` (Int, default `0`): portion of `principal` representing penalties or interest,
  excluded from the interest-bearing base per Art. 139(10).
- `isPenaltyOrInterest` (Bool, default `false`): if `true`, entire claim is excluded per Art. 139(10).
- `daysHeld` (Int, default `0`): calendar days from over-collection to actual offset/refund (Art. 118(4));
  for `kind = "overpaidLateRefund"`, total calendar days from application to refund unless `daysPastDeadline` is set.
- `daysPastDeadline` (Int, optional): direct calendar days past the statutory refund deadline for
  `kind = "overpaidLateRefund"` (Art. 117(6)).
- `extendedReview` (Bool, default `false`): for `kind = "overpaidLateRefund"`, `true` applies the 15-day
  extended review window (10 + 5 days) rather than the standard 10-day window (Art. 117(2)).
- `kind` (String, default `"overCollected"`): `"overCollected"` (Art. 118) or `"overpaidLateRefund"` (Art. 117(6)).
- `appliedWithin60Days` (Bool, default `true`): application filed within 60 days (Art. 118(3)).
- `courtDecision` (Bool, default `false`): claim follows an effective court decision (Art. 118(1),(3)).
- `withinLimitation` (Bool, default `true`): application filed within the 5-year limitation period
  (Art. 118(1), Art. 123(1)).
- `textVariant` (String, default `"tj"`): `"tj"` applies the authentic Tajik text of Art. 118(6);
  `"ruLiteral"` (also `"ru"`, `"enLiteral"`) models the literal Russian/English translation of Art. 118(6)
  (0 taxpayer-favour interest) and records an `unsupported` note on the bilingual text divergence.
-/

namespace TjGlobal.Y2026.Req56OverCollectedInterest
open TaxKernel TaxKernel.Global

/-- Statutory daily interest rate in basis points of 1% (0.04% = 4 / 10000 per calendar day), TC Art. 139(6). -/
def dailyRateNum : Int := 4
def dailyRateDen : Int := 10000

/-- One over-collected or late-refunded overpaid tax interest claim. -/
structure Claim where
  principal : Int := 0
  penaltyAndInterestPortion : Int := 0
  isPenaltyOrInterest : Bool := false
  daysHeld : Int := 0
  daysPastDeadline : Option Int := none
  extendedReview : Bool := false
  kind : String := "overCollected"
  appliedWithin60Days : Bool := true
  courtDecision : Bool := false
  withinLimitation : Bool := true
  textVariant : String := "tj"
  deriving Repr, BEq, Inhabited

def optIntField (j : Lean.Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
      if n.exponent == 0 then some n.mantissa else some (intField j k)
  | _ => none

def parseClaim (j : Lean.Json) : Claim :=
  { principal := TaxKernel.K.«principal».int j
    penaltyAndInterestPortion := TaxKernel.K.«penaltyAndInterestPortion».int j
    isPenaltyOrInterest := TaxKernel.K.«isPenaltyOrInterest».bool j false
    daysHeld := TaxKernel.K.«daysHeld».int j
    daysPastDeadline := optIntField j "daysPastDeadline"
    extendedReview := TaxKernel.K.«extendedReview».bool j false
    kind := TaxKernel.K.«kind».str j "overCollected"
    appliedWithin60Days := TaxKernel.K.«appliedWithin60Days».bool j true
    courtDecision := TaxKernel.K.«courtDecision».bool j false
    withinLimitation := TaxKernel.K.«withinLimitation».bool j true
    textVariant := TaxKernel.K.«textVariant».str j "tj" }

def decodeClaimsValue (v : Lean.Json) : List Claim :=
  match v with
  | .arr xs => xs.toList.map parseClaim
  | .obj _ => [parseClaim v]
  | _ => []

/-- Read claim(s) from `company.overCollectedRefund` (for company entities) else top-level `overCollectedRefund`. -/
def claimsOf (g : CanonGlobal) : List Claim :=
  let fromCompany : List Claim :=
    if g.entity == .company then
      match g.raw.getObjVal? TaxKernel.K.«company».name with
      | .ok compObj =>
          match compObj.getObjVal? TaxKernel.K.«overCollectedRefund».name with
          | .ok v => decodeClaimsValue v
          | .error _ => []
      | .error _ => []
    else []
  if !fromCompany.isEmpty then fromCompany
  else
    match g.raw.getObjVal? TaxKernel.K.«overCollectedRefund».name with
    | .ok v => decodeClaimsValue v
    | .error _ => []

def isRuLiteralVariant (s : String) : Bool :=
  let v := s.toLower
  v == "ruliteral" || v == "ru" || v == "enliteral"

def isOverpaidLate (s : String) : Bool :=
  let k := s.toLower
  k == "overpaidlaterefund" || k == "overpaid"

/-- Eligible tax principal after excluding penalty and interest components per TC Art. 139(10). -/
def eligiblePrincipal (c : Claim) : Int :=
  if c.isPenaltyOrInterest then 0
  else pos (pos c.principal - pos c.penaltyAndInterestPortion)

/-- Calendar days accruing taxpayer-favour interest under TC Arts. 117(2),(6) and 118(1),(3)-(6). -/
def effectiveDays (c : Claim) : Int :=
  if isOverpaidLate c.kind then
    if !(c.withinLimitation || c.courtDecision) then 0
    else
      match c.daysPastDeadline with
      | some d => pos d
      | none =>
          let reviewDays : Int := if c.extendedReview then 15 else 10
          pos (c.daysHeld - reviewDays)
  else
    if isRuLiteralVariant c.textVariant then 0
    else if !(c.withinLimitation || c.courtDecision) then 0
    else if !(c.appliedWithin60Days || c.courtDecision) then 0
    else pos c.daysHeld

/-- Taxpayer-favour interest in TJS (rounded down to whole somoni), TC Art. 139(6): 0.04% per calendar day. -/
def interestAmount (c : Claim) : Int :=
  let base := eligiblePrincipal c
  let days := effectiveDays c
  if base ≤ 0 || days ≤ 0 then 0
  else divR .down (base * dailyRateNum * days) dailyRateDen

def claimCharge (idx : Nat) (c : Claim) : Option Charge :=
  let p := pos c.principal
  if p ≤ 0 then none
  else
    let base := eligiblePrincipal c
    let interest := interestAmount c
    let (taxName, eventName, statuteRef) :=
      if isOverpaidLate c.kind then
        ("Interest on late refund of overpaid tax",
         s!"overpaid refund {idx + 1}",
         "Tax Code TJ (17 June 2026 ed.) arts. 117(2),(6), 139(6)(2), 139(10): 0.04% per calendar day past the 10-day (15-day extended) review period; no interest on penalties or interest")
      else if isRuLiteralVariant c.textVariant then
        ("Interest on over-collected tax refund/credit (RU/EN text variant)",
         s!"over-collected refund {idx + 1}",
         "Tax Code TJ art. 118(6) RU/EN translation ('not in favor of the taxpayer'): 0 taxpayer-favour interest; diverges from authentic Tajik text (17 June 2026 ed.)")
      else
        ("Interest on over-collected tax refund/credit",
         s!"over-collected refund {idx + 1}",
         "Tax Code TJ (17 June 2026 ed.) arts. 118(1)-(6), 123(1), 139(6)(3), 139(10): 0.04% per calendar day from over-collection to actual offset/refund (authentic Tajik text); no interest on penalties or interest")
    some (charge .other taxName p (fun _ => base) (fun _ => 0) interest true
      (event := eventName) (level := .central) (bearer := .entity) (statute := statuteRef))

def family : Family :=
  { name := "6000 interest on over-collected tax refunds/credits (Tax Code art. 118(6), 139(6))"
    covers := [.other]
    run := fun _ g _ =>
      if g.year != 2026 then []
      else (claimsOf g).zipIdx.filterMap fun (c, i) => claimCharge i c }

def unsupported (g : CanonGlobal) : List String :=
  if g.year != 2026 then []
  else
    let cs := claimsOf g
    if cs.any (fun c => !isOverpaidLate c.kind && isRuLiteralVariant c.textVariant && pos c.principal > 0) then
      ["6000 Tax Code TJ art. 118(6) bilingual text divergence: authentic Tajik text (17 June 2026 ed.) provides taxpayer-favour interest at 0.04%/day (art. 139(6)(3)), whereas the Russian/English translation states 'not in favor of the taxpayer'; ruLiteral variant applied (0 interest)."]
    else []

/-! ## Unit checks -/

-- Benchmark: TJS 1,000,000 over-collected tax held 180 days -> 1,000,000 * 4 * 180 / 10,000 = 72,000 TJS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestAmount { principal := 1000000, daysHeld := 180 } == 72000

-- Annual check: TJS 1,000,000 held 365 days -> 146,000 TJS (14.60% p.a.)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestAmount { principal := 1000000, daysHeld := 365 } == 146000

-- RU/EN literal text variant -> 0 interest
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestAmount { principal := 1000000, daysHeld := 180, textVariant := "ruLiteral" } == 0

-- 60-day application rule (Art. 118(3)) and court decision override
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestAmount { principal := 1000000, daysHeld := 180, appliedWithin60Days := false, courtDecision := false } == 0
#guard interestAmount { principal := 1000000, daysHeld := 180, appliedWithin60Days := false, courtDecision := true } == 72000

-- 5-year limitation period (Art. 118(1), 123(1)) and court decision override
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestAmount { principal := 1000000, daysHeld := 180, withinLimitation := false, courtDecision := false } == 0
#guard interestAmount { principal := 1000000, daysHeld := 180, withinLimitation := false, courtDecision := true } == 72000

-- Art. 139(10) exclusion of penalty and interest portions
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestAmount { principal := 1000000, penaltyAndInterestPortion := 250000, daysHeld := 180 } == 54000
#guard interestAmount { principal := 1000000, isPenaltyOrInterest := true, daysHeld := 180 } == 0

-- Art. 117(2),(6) late refund of overpaid tax: 10-day normal vs 15-day extended window
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestAmount { principal := 1000000, daysHeld := 40, kind := "overpaidLateRefund" } == 12000
#guard interestAmount { principal := 1000000, daysHeld := 40, extendedReview := true, kind := "overpaidLateRefund" } == 10000
#guard interestAmount { principal := 1000000, daysHeld := 8, kind := "overpaidLateRefund" } == 0
#guard interestAmount { principal := 1000000, daysPastDeadline := some 25, kind := "overpaidLateRefund" } == 10000

-- Charge well-formedness & negative due (refundable credit reducing entity total tax)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((claimCharge 0 { principal := 1000000, daysHeld := 180 }).map fun c => (c.oecd, c.base, c.relieved, c.gross, c.credit, c.due))
       == some (.other, 1000000, 1000000, 0, 72000, -72000)

-- Absent input -> silent (no charges)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] { id := "TJ_ref118", year := 2026, entity := .company, household := { id := "TJ_ref118" }, company := { turnover := 5000000, profit := 1000000 } } []).map (·.due)) == []

-- Non-2026 year -> silent even if claim present
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] { id := "TJ_2025", year := 2025, entity := .company, household := { id := "TJ_2025" }, raw := Lean.Json.mkObj [("overCollectedRefund", Lean.Json.mkObj [("principal", Lean.Json.num 1000000), ("daysHeld", Lean.Json.num 180)])] } []).map (·.due)) == []

-- 2026 company.overCollectedRefund -> -72000 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] { id := "TJ_ref118", year := 2026, entity := .company, household := { id := "TJ_ref118" }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("overCollectedRefund", Lean.Json.mkObj [("principal", Lean.Json.num 1000000), ("daysHeld", Lean.Json.num 180)])])] } []).map (·.due)) == [-72000]

end TjGlobal.Y2026.Req56OverCollectedInterest
