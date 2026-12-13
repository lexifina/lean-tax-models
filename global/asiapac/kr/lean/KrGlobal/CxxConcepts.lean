import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# KR: cross-border and time concepts (CXX; optional inputs, absent by default)

Concept keys of the input registry (`"by": "CXX"`, `"concept": true`), read on each adult of a household line:
`yearsResident` (tax years since the adult became resident, 0 = the year of arrival), `yearsNonResidentBefore`
(consecutive tax years of non-residence before that), `inboundRegimeElected` (the adult applied for a regime that
needs an application or a ruling), `daysOutsideCountry` and `wagesForWorkAbroad` (remuneration for employment
exercised abroad, not in `wages`), `taxResident` (false: taxed as a non-resident on the employment income) and
`departureDate` (the day the adult ceases to be resident; holdings in `assets[]` with `cost` and `stakeBp`). Each
rule below is the statute's; a line without these keys books nothing here, so
every output is byte-identical (cover/CXX/compat/kr.txt). The income tax effect is the 1.x income tax with the
adjusted wages less the 1.x income tax without (stacked), plus a flat-rate tax where the statute replaces the scale.

**Korea.** 조세특례제한법 제18조의2 (외국인근로자에 대한 과세특례): a foreign worker who begins work in Korea by 31 December
2026 may elect to be taxed at 19 % of the wage income instead of the scale, for 20 years from the start of work
(local income tax 10 % of it: 1.9 %).
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-/

namespace KrGlobal.CxxConcepts
open TaxKernel TaxKernel.Global Lean

def optInt (j : Json) (ks : List String) : Option Int :=
  ks.findSome? fun k => match j.getObjVal? k with
    | .ok (.num n) => some (numToInt n)
    | _ => none
def optBool (j : Json) (ks : List String) : Option Bool :=
  ks.findSome? fun k => match j.getObjVal? k with
    | .ok (.bool b) => some b
    | _ => none
def optStr (j : Json) (ks : List String) : Option String :=
  ks.findSome? fun k => match j.getObjVal? k with
    | .ok (.str s) => some s
    | _ => none
def adultsJ (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr g.household.raw).toList
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000

def withWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- how a newcomer regime relieves the employment income -/
inductive Kind where
  | exempt   -- `part` is left out of the taxable wages
  | flat     -- `part` is taxed at `flatBp` instead of the scale
  deriving Inhabited, BEq

/-- a newcomer regime: applies in tax years `firstYear ≤ yearsResident < years`, after at least `minAbsent` years of
non-residence, for an arrival in `arrivalFrom..arrivalTo` (tax year less `yearsResident`), on wages of at least
`minWages`; `election`: only when `inboundRegimeElected` (unless the wages exceed `autoAbove` ≥ 0); `foreignersOnly`:
not for a national (adult `national` true or `nationality` = the country). -/
structure Inbound where
  name : String
  statute : String
  firstYear : Int := 0
  years : Int
  minAbsent : Int := 0
  arrivalFrom : Int := 0
  arrivalTo : Int := 9999
  minWages : Int := 0
  election : Bool := false
  autoAbove : Int := -1
  foreignersOnly : Bool := false
  kind : Kind := .exempt
  flatBp : Int := 0
  /-- the amount relieved, from the wages and whether a child under 18 lives in the household -/
  part : Int → Bool → Int
  deriving Inhabited

/-- remuneration for work abroad: exempt in the share `exemptBp` (at most `cap` a year, `cap` < 0: none) when the adult
spent at least `minDays` days outside the country; the rest is taxed as wages -/
structure ForeignWork where
  name : String
  statute : String
  minDays : Int
  exemptBp : Int := 10000
  /-- cap on the exempt part of the wages for work abroad of one adult (money units, for the tax year); `none`: no cap (L061, reviewer D2: was the sentinel -1) -/
  cap : Option Int := none
  deriving Inhabited

/-- tax on the employment income of an adult who is not resident (`taxResident` false) -/
inductive NrKind where
  | flat (bp : Int)                       -- the wages taxed at `bp` instead of the scale
  | atLeast (bp : Int)                    -- the scale, but at least `bp` of the wages
  | bands (bs : List (Int × Int))         -- marginal bands (lower bound, bp) on the wages instead of the scale
  deriving Inhabited

structure NonResident where
  name : String
  statute : String
  kind : NrKind
  /-- a flat rate for residents of `altStates` (adult `residenceCountry`), −1: none -/
  altBp : Int := -1
  altStates : List String := []
  /-- an amount a year deducted from the wages before a flat rate -/
  deduction : Int := 0
  deriving Inhabited

/-- tax on the gain deemed realised when the adult ceases to be resident (`departureDate` in the tax year) -/
inductive ExitKind where
  | flat (bp : Int)                       -- the gain taxed at `bp`
  | ordinary (inclBp : Int)               -- this share of the gain added to the adult's income at the scale
  | bands (bs : List (Int × Int))         -- marginal bands on the gain
  deriving Inhabited

/-- holdings of `kinds` held by the departing adult (`assets[]` with `person`; gain = `value` less `cost`; `stakeBp`
per holding); conditions: `yearsResident` at least `minYears` (absent: taken as met), each holding's stake at least
`minStakeBp`, and the total value above `minTotalValue` or a holding with stake ≥ `orStakeBp` worth more than
`orValue` (no threshold: always), the total gain above `minTotalGain` -/
structure Exit where
  name : String
  statute : String
  kinds : List AssetKind
  minYears : Int := 0
  minStakeBp : Int := -1
  minTotalValue : Int := -1
  orStakeBp : Int := -1
  orValue : Int := 0
  minTotalGain : Int := -1
  kind : ExitKind
  deriving Inhabited

/-- a rule keyed to the day the asset sold was acquired (`acquisitionDate` on the disposal) -/
inductive AcqKind where
  | exempt                                -- the gain is disregarded
  | gainShareOfProceeds (bp : Int)        -- the gain is taken as this share of the proceeds
  deriving Inhabited

structure AcqRule where
  name : String
  statute : String
  kinds : List AssetKind
  /-- acquired before this day. L057 (reviewer D4 2026-12-12): a typed calendar day checked when the table is built (was a
  `YYYY-MM-DD` String, compared as text; `iso` gives the same text) -/
  before : TaxKernel.Global.CalDay
  /-- and on or after this day (`none` = no lower bound; L057, reviewer D4: was a String, `""` for none) -/
  onOrAfter : Option TaxKernel.Global.CalDay := none
  /-- only holdings below this stake (bp; −1 = any) -/
  stakeBelowBp : Int := -1
  kind : AcqKind := .exempt
  deriving Inhabited

/-- The cross-border and time rules of one model (inbound regimes, work abroad (`ForeignWork`), non-residents, exit,
acquisition dates). **Year (L055, reviewer D4 2026-12-12):** the year is not a field: `wrapModel` asks `rules m.year` for
the year of each model of the dated model, and in this model `rules` ignores the year, so one rule set holds for every
year it answers (the 2025 base and its year plans); a rule that changes with the year must branch in `rules`. -/
structure Rules where
  inbound : List Inbound := []
  foreignWork : Option ForeignWork := none
  nonResident : Option NonResident := none
  exit : Option Exit := none
  acq : List AcqRule := []
  /-- `purchaserStatus` values (citizen, permanentResident, foreignResident, nonResidentCitizen, nonResident) that the
  statute's purchase rules treat as a non-resident or foreign buyer (the model's `nonResident` purchase flag) -/
  purchaserForeign : List String := []
  purchaserStatute : String := ""
  deriving Inhabited

def bandsTax (bs : List (Int × Int)) (x : Int) : Int :=
  let his : List (Option Int) := ((bs.drop 1).map (fun b => some b.1)) ++ [none]
  (bs.zip his).foldl (fun s (b, hi) =>
    let top := match hi with
      | some h => min x h
      | none => x
    s + mulBp (max 0 (top - b.1)) b.2) 0

def isNational (cc : String) (a : Json) : Bool :=
  (optBool a [TaxKernel.K.«national».name]).getD false || (optStr a [TaxKernel.K.«nationality».name]).getD "" == cc

-- 조세특례제한법 제18조의2 제2항·제3항·제5항 (법률 제21467호, lsiSeq=284389, efYd=20260918; 2025/2026 동일):
-- 외국인근로자가 신청(inboundRegimeElected)한 경우 국내 최초 근로제공일(2026-12-31 이전)부터 20년 이내 과세기간의 근로소득은
-- 종합소득과세표준에 합산하지 아니하고 19 % 단일세율(지방세특례제한법 제106조의2 개인지방소득세 1.9 % 별도, 합계 20.9 %) 적용.
def optBoolFallback (js : List Json) (ks : List String) : Option Bool :=
  js.findSome? fun j => optBool j ks

def optIntFallback (js : List Json) (ks : List String) : Option Int :=
  js.findSome? fun j => optInt j ks

def optStrFallback (js : List Json) (ks : List String) : Option String :=
  js.findSome? fun j => optStr j ks

-- 조세특례제한법 제18조의2 제2항·제3항·제5항 (2025/2026, lsiSeq=284389): ENG44 residenceYears 및 electionMade="inboundFlat19" 지원
def inboundFor (cc : String) (rs : Rules) (year : Int) (a : Json) (w : Int)
    (extraJs : List Json := []) : Option Inbound :=
  let js := a :: extraJs
  let elected := (optBoolFallback js ["inboundRegimeElected"]).getD false
    || (optStrFallback js ["electionMade"]).getD "" == "inboundFlat19"
  let yOpt := optIntFallback js ["yearsResident", "residenceYears"]
  match yOpt with
  | none =>
    if !elected then none
    else
      let y : Int := 0
      let absent := (optIntFallback js ["yearsNonResidentBefore"]).getD 1000
      rs.inbound.find? fun r =>
        r.election && decide (r.firstYear ≤ y) && decide (y < r.years) && decide (absent ≥ r.minAbsent)
        && decide (r.arrivalFrom ≤ year - y) && decide (year - y ≤ r.arrivalTo) && decide (w ≥ r.minWages)
        && (!r.foreignersOnly || !isNational cc a)
  | some y =>
    let absent := (optIntFallback js ["yearsNonResidentBefore"]).getD 1000
    rs.inbound.find? fun r =>
      decide (r.firstYear ≤ y) && decide (y < r.years) && decide (absent ≥ r.minAbsent)
      && decide (r.arrivalFrom ≤ year - y) && decide (year - y ≤ r.arrivalTo) && decide (w ≥ r.minWages)
      && (!r.election || elected || (decide (r.autoAbove ≥ 0) && decide (w > r.autoAbove)))
      && (!r.foreignersOnly || !isNational cc a)

def inboundCharges (cc : String) (rs : Rules) (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let c := g.household
  let child := c.children.any (fun k => decide (k.age < 18))
  let year : Int := (optInt g.raw [TaxKernel.K.«year».name]).getD ((optInt c.raw [TaxKernel.K.«year».name]).getD 2025)
  let extraJs := [c.raw, g.raw]
  (adultsJ g).zipIdx.filterMap fun (a, i) =>
    let w := ((c.adults[i]?).map (·.wages)).getD 0
    if w ≤ 0 then none else
    match inboundFor cc rs year a w extraJs with
    | none => none
    | some r =>
      let part := max 0 (min (max 0 w) (r.part (max 0 w) child))
      if part ≤ 0 then none else
      let base := jsonIncomeTax (pit args c)
      let d := jsonIncomeTax (pit args (withWages c i (-part))) - base + (if r.kind == .flat then mulBp part r.flatBp else 0)
      let noteY := if (optIntFallback (a :: extraJs) ["yearsResident", "residenceYears"]).isNone then "; yearsResident not given: taken as 0 (within 20-year window)" else ""
      let noteA := if r.minAbsent > 0 && (optIntFallback (a :: extraJs) ["yearsNonResidentBefore"]).isNone then "; yearsNonResidentBefore not given: taken as met" else ""
      some (flatCharge .pit s!"{r.name} (adult {i + 1})" d (base := part) (statute := r.statute ++ noteY ++ noteA))

def foreignWorkCharges (rs : Rules) (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.foreignWork with
  | none => []
  | some f =>
    let c := g.household
    let adds := (adultsJ g).zipIdx.filterMap fun (a, i) =>
      match optInt a [TaxKernel.K.«wagesForWorkAbroad».name] with
      | none => none
      | some fw =>
        let days := (optInt a [TaxKernel.K.«daysOutsideCountry».name]).getD 0
        let ex0 := if days ≥ f.minDays then mulBp (max 0 fw) f.exemptBp else 0
        let ex := if let some c := f.cap.filter (0 ≤ ·) then min ex0 c else ex0
        some (i, max 0 fw - ex)
    if adds.isEmpty then [] else
    let c' := adds.foldl (fun acc (i, d) => withWages acc i d) c
    [flatCharge .pit s!"{f.name}: remuneration for work abroad (taxable part)"
      (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args c)) (base := adds.foldl (fun s (_, d) => s + d) 0) (statute := f.statute)]

def nonResidentCharges (rs : Rules) (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.nonResident with
  | none => []
  | some n =>
    let c := g.household
    (adultsJ g).zipIdx.filterMap fun (a, i) =>
      if (optBool a [TaxKernel.K.«taxResident».name]) != some false then none else
      let w := max 0 (((c.adults[i]?).map (·.wages)).getD 0)
      let scale := jsonIncomeTax (pit args c) - jsonIncomeTax (pit args (withWages c i (-w)))
      let alt := decide (n.altBp ≥ 0) && n.altStates.contains ((optStr a [TaxKernel.K.«residenceCountry».name]).getD "")
      let t := match n.kind with
        | .flat bp => mulBp (max 0 (w - n.deduction)) (if alt then n.altBp else bp)
        | .atLeast bp => max scale (mulBp w bp)
        | .bands bs => bandsTax bs w
      some (flatCharge .pit s!"{n.name} (adult {i + 1})" (t - scale) (base := w) (statute := n.statute))

-- 소득세법 제118조의9 제1항, 시행령 제178조의8·제167조의8 제1항·제157조 제1항 (2025/2026 동일):
-- 국외전출자 국내주식등 대주주 판정 (상장주식: 지분율 1% 이상 또는 시가총액 50억원 이상; 비상장주식: 지분율 4% 이상 또는 시가총액 10억원 이상; 국외주식 제외)
def krExitHoldingQualifies (x : Asset) (rj : Json) : Bool :=
  if (optBool rj [TaxKernel.K.«foreign».name]).getD false then false
  else
    let akStr := (optStr rj [TaxKernel.K.«kind».name, TaxKernel.K.«assetKind».name]).getD ""
    let isShare := x.kind == .listedShares || x.kind == .unlistedShares || akStr == "shares"
    if !isShare then false
    else
      let listed := if x.kind == .unlistedShares then false
        else if x.kind == .listedShares then true
        else (optBool rj [TaxKernel.K.«listed».name]).getD true
      let stake := (optInt rj [TaxKernel.K.«stakeBp».name, TaxKernel.K.«participationBp».name]).getD 0
      if listed then decide (stake ≥ 100) || decide (x.value ≥ 5000000000)
      else decide (stake ≥ 400) || decide (x.value ≥ 1000000000)

def exitCharges (rs : Rules) (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.exit with
  | none => []
  | some e =>
    let c := g.household
    let year : Int := (optInt g.raw [TaxKernel.K.«year».name]).getD ((optInt c.raw [TaxKernel.K.«year».name]).getD 2025)
    let ra := (TaxKernel.K.«assets».arr g.raw).toList
    (adultsJ g).zipIdx.filterMap fun (a, i) =>
      match optStr a [TaxKernel.K.«departureDate».name] with
      | none => none
      | some d =>
        if ((d.take 4).toString.toInt?) != some year then none else
        let yrs := (optInt a [TaxKernel.K.«yearsResident».name, TaxKernel.K.«residenceYears».name]).getD 1000
        let hs := (g.assets.zipIdx.filter fun (x, k) =>
            let rj := ra.getD k Json.null
            x.person == i && krExitHoldingQualifies x rj).map
          fun (x, k) =>
            let rj := ra.getD k Json.null
            (x.value, (optInt rj [TaxKernel.K.«cost».name]).getD x.value, (optInt rj [TaxKernel.K.«stakeBp».name, TaxKernel.K.«participationBp».name]).getD 0)
        let gain := hs.foldl (fun s (v, co, _) => s + max 0 (v - co)) 0
        if !(decide (yrs ≥ e.minYears)) || hs.isEmpty || !(decide (gain > e.minTotalGain)) || gain == 0 then none else
        let t := match e.kind with
          | .flat bp => mulBp gain bp
          | .bands bs => bandsTax bs gain
          | .ordinary incl => jsonIncomeTax (pit args (withWages c i (mulBp gain incl))) - jsonIncomeTax (pit args c)
        if t == 0 then none else
        some (flatCharge .pit s!"{e.name} (adult {i + 1})" t (event := s!"departure {d}") (base := gain) (statute := e.statute))

/-- whole months from date `a` to date `b` (YYYY-MM-DD), 0 when unreadable or negative -/
def monthsBetween (a b : String) : Nat :=
  let p (s : String) (i n : Nat) : Int := (((s.drop i).take n).toString.toInt?).getD 0
  let m := (p b 0 4 * 12 + p b 5 2) - (p a 0 4 * 12 + p a 5 2) - (if p b 8 2 < p a 8 2 then 1 else 0)
  if a.length < 10 || b.length < 10 then 0 else (max 0 m).toNat

/-- concept `acquisitionDate` on a disposal: the holding period (`heldMonths`, when the disposal does not give it) and the
year acquired (`acquiredYear`) are counted from it to the disposal's `date` (else the line's, else 1 July of the tax
year), and the rules keyed to the acquisition date apply. A line without the key is returned unchanged. -/
def acqAdjust (rs : Rules) (g : CanonGlobal) : CanonGlobal :=
  let ra := (TaxKernel.K.«disposals».arr g.raw).toList
  if !(ra.any fun r => (optStr r [TaxKernel.K.«acquisitionDate».name]).isSome) then g else
  let year : Int := (optInt g.raw [TaxKernel.K.«year».name]).getD ((optInt g.household.raw [TaxKernel.K.«year».name]).getD 2025)
  let lineDate := (optStr g.raw [TaxKernel.K.«date».name]).getD s!"{year}-07-01"
  let one (d : Disposal) (r : Json) : Disposal × Json :=
    match optStr r [TaxKernel.K.«acquisitionDate».name] with
    | none => (d, r)
    | some a =>
      let sold := (optStr r [TaxKernel.K.«date».name]).getD lineDate
      let hm := if (optInt r [TaxKernel.K.«heldMonths».name]).isSome then d.heldMonths else monthsBetween a sold
      let ay := if (optInt r [TaxKernel.K.«acquiredYear».name]).isSome then d.acquiredYear else ((((a.take 4).toString.toNat?)).getD 0)
      let d1 := { d with heldMonths := hm, acquiredYear := ay }
      let r1 := match r with
        | .obj _ => (r.setObjVal! TaxKernel.K.«heldMonths».name (toJson hm)).setObjVal! TaxKernel.K.«acquiredYear».name (toJson ay)
        | _ => r
      let stake := (optInt r [TaxKernel.K.«stakeBp».name]).getD d.stakeBp
      match rs.acq.find? (fun x => x.kinds.contains d.kind && decide (a < x.before.iso) && x.onOrAfter.all (fun d => decide (a ≥ d.iso))
          && (decide (x.stakeBelowBp < 0) || decide (stake < x.stakeBelowBp))) with
      | none => (d1, r1)
      | some x =>
        match x.kind with
        | .exempt => ({ d1 with proceeds := d1.cost + d1.costs }, r1)
        | .gainShareOfProceeds bp => ({ d1 with cost := d1.proceeds - mulBp d1.proceeds bp - d1.costs }, r1)
  let pairs := (g.disposals.zipIdx.map fun (d, i) => one d (ra.getD i Json.null))
  let raw' := match g.raw with
    | .obj _ => g.raw.setObjVal! TaxKernel.K.«disposals».name (Json.arr (pairs.map (·.2)).toArray)
    | _ => g.raw
  { g with disposals := pairs.map (·.1), raw := raw' }

/-- concept `purchaserStatus` on a purchase: the buyer is a non-resident or foreign buyer for the statute's purchase
rules when the status is one the country lists (`purchaserForeign`); a line without the key is returned unchanged -/
def buyerAdjust (rs : Rules) (g : CanonGlobal) : CanonGlobal :=
  let ra := (TaxKernel.K.«purchases».arr g.raw).toList
  if rs.purchaserForeign.isEmpty || !(ra.any fun r => (optStr r [TaxKernel.K.«purchaserStatus».name]).isSome) then g else
  let one (p : Purchase) (r : Json) : Purchase × Json :=
    match optStr r [TaxKernel.K.«purchaserStatus».name] with
    | none => (p, r)
    | some s =>
      let nr := rs.purchaserForeign.contains s
      ({ p with nonResident := nr }, match r with | .obj _ => r.setObjVal! TaxKernel.K.«nonResident».name (toJson nr) | _ => r)
  let pairs := g.purchases.zipIdx.map fun (p, i) => one p (ra.getD i Json.null)
  let raw' := match g.raw with
    | .obj _ => g.raw.setObjVal! TaxKernel.K.«purchases».name (Json.arr (pairs.map (·.2)).toArray)
    | _ => g.raw
  { g with purchases := pairs.map (·.1), raw := raw' }

/-- the statutes of the acquisition-date rules that touched a line, listed as a note -/
def acqNotes (rs : Rules) (g : CanonGlobal) : List String :=
  let ra := (TaxKernel.K.«disposals».arr g.raw).toList
  if !(ra.any fun r => (optStr r [TaxKernel.K.«acquisitionDate».name]).isSome) || rs.acq.isEmpty then [] else
  ["disposals: acquisitionDate read (holding period from it; " ++ String.intercalate "; " (rs.acq.map (·.statute)) ++ ")"]

def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "외국인근로자 단일세율 과세특례 (조특법 18조의2)",
        statute := "조세특례제한법 제18조의2 제2항·제3항·제5항: 19 % of the wage income separately (no deductions or credits), for 20 years from the start of work in Korea (arrival by 2026-12-31), on election; 지방세특례제한법 제106조의2: local income tax 10 % of the national rate (1.9 %)",
        years := 20, arrivalTo := 2026, election := true, foreignersOnly := true, kind := .flat, flatBp := 2090,
        part := fun w _ => w }],
    -- 소득세법 제118조의9·제118조의10·제118조의11 (2024.12.31 신설, 2025/2026 동일, lsiSeq=280405),
    -- 소득세법 시행령 제178조의8·제167조의8 제1항·제157조 제1항 (lsiSeq=290841),
    -- 지방세법 제103조 제4항·제103조의3 제8항 (2025 lsiSeq=268065 & 2026 지방세법_20260701):
    -- 출국 전 10년 중 국내 주소·거소 5년 이상 거주 대주주(상장 1%/50억, 비상장 4%/10억)의 국내주식등 평가이익에서 연 250만원 공제 후
    -- 3억원 이하 20% + 지방소득세 2% = 22%, 3억원 초과 25% + 지방소득세 2.5% = 27.5%
    exit := some
      { name := "국외전출세 (거주자 출국 시 국내주식등 양도소득세·지방소득세)",
        statute := "소득세법 제118조의9 제1항·제118조의10 제4항(연 250만원 공제)·제118조의11(3억원 이하 20%, 초과 25%), 시행령 제178조의8·제167조의8·제157조(대주주 상장 1%/50억·비상장 4%/10억), 지방세법 제103조 제4항·제103조의3 제8항(지방소득세 2%/2.5%, 합계 22%/27.5%)",
        kinds := [.listedShares, .unlistedShares],
        minYears := 5,
        minTotalGain := 2500000,
        kind := .bands [(0, 0), (2500000, 2200), (302500000, 2750)] } }

def family (yr : String) (pit : List String → HouseholdLine → Json) : Family :=
  { name := "cross-border and time concepts (CXX)", covers := [],
    run := fun args g _ => if g.companyOnly then [] else
      let cs := inboundCharges "KR" (rules yr) pit args g ++ foreignWorkCharges (rules yr) pit args g
        ++ nonResidentCharges (rules yr) pit args g ++ exitCharges (rules yr) pit args g
      -- a year whose income tax is not modelled (the PIT line is null) books nothing here either
      if cs.isEmpty then [] else
      match pit args g.household with
      | .null => []
      | _ => cs }

def wrapModel (m : GlobalModel) : GlobalModel :=
  let rs := rules (toString m.year)
  { m with families := (m.families.map fun f => { f with run := fun a g p => f.run a (buyerAdjust rs (acqAdjust rs g)) p }) ++ [family (toString m.year) m.pit] }
def wrap (d : DatedModel) : DatedModel := { d with base := wrapModel d.base, years := d.years.map wrapModel }

-- 소득세법 제118조의9~제118조의11, 지방세법 제103조의3 제8항 guards (2025/2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bandsTax [(0, 0), (2500000, 2200), (302500000, 2750)] 2500000 == 0
#guard bandsTax [(0, 0), (2500000, 2200), (302500000, 2750)] 302500000 == 66000000
#guard bandsTax [(0, 0), (2500000, 2200), (302500000, 2750)] 402500000 == 93500000
#guard krExitHoldingQualifies { kind := .listedShares, value := 100000000 } (Json.mkObj [("stakeBp", toJson (100 : Int))]) == true
#guard krExitHoldingQualifies { kind := .listedShares, value := 4999999999 } (Json.mkObj [("stakeBp", toJson (99 : Int))]) == false
#guard krExitHoldingQualifies { kind := .listedShares, value := 5000000000 } (Json.mkObj [("stakeBp", toJson (50 : Int))]) == true
#guard krExitHoldingQualifies { kind := .unlistedShares, value := 999999999 } (Json.mkObj [("stakeBp", toJson (399 : Int))]) == false
#guard krExitHoldingQualifies { kind := .unlistedShares, value := 1000000000 } (Json.mkObj [("stakeBp", toJson (100 : Int))]) == true
#guard krExitHoldingQualifies { kind := .unlistedShares, value := 500000000 } (Json.mkObj [("stakeBp", toJson (400 : Int))]) == true
#guard krExitHoldingQualifies { kind := .listedShares, value := 5000000000 } (Json.mkObj [("stakeBp", toJson (500 : Int)), ("foreign", toJson true)]) == false

end KrGlobal.CxxConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : KrGlobal.CxxConcepts.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : KrGlobal.CxxConcepts.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : KrGlobal.CxxConcepts.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : KrGlobal.CxxConcepts.mulBp 1 4999 = 0 := by decide
example : KrGlobal.CxxConcepts.mulBp 1 5001 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : KrGlobal.CxxConcepts.bandsTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : KrGlobal.CxxConcepts.bandsTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : KrGlobal.CxxConcepts.bandsTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: calendar, 15 Jan 2020 to 14 Mar 2021 is 13 whole months; the 14th completes on 15 Mar 2021)
#guard KrGlobal.CxxConcepts.monthsBetween "2020-01-15" "2021-03-14" == 13
#guard KrGlobal.CxxConcepts.monthsBetween "2020-01-15" "2021-03-15" == 14
-- provenance: property (independent expected value: calendar, ten years are 120 months)
#guard KrGlobal.CxxConcepts.monthsBetween "2016-07-01" "2026-07-01" == 120
-- provenance: property (independent expected value: calendar, an end date before the start has no whole month (documented as 0))
#guard KrGlobal.CxxConcepts.monthsBetween "2025-06-30" "2025-06-01" == 0
-- provenance: property (independent expected value: schema, dates are YYYY-MM-DD; another form is unreadable (documented as 0))
#guard KrGlobal.CxxConcepts.monthsBetween "2025-6-1" "2026-01-01" == 0
#guard KrGlobal.CxxConcepts.monthsBetween "2025-01-01" "2026-6-1" == 0
-- B1 helper tests: end
