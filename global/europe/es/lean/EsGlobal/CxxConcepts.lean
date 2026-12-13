import TaxKernel.Global2
import EsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# ES: cross-border and time concepts (CXX; optional inputs, absent by default)

Concept keys of the input registry (`"by": "CXX"`, `"concept": true`), read on each adult of a household line:
`yearsResident` (tax years since the adult became resident, 0 = the year of arrival), `yearsNonResidentBefore`
(consecutive tax years of non-residence before that), `inboundRegimeElected` (the adult applied for a regime that
needs an application or a ruling), `daysOutsideCountry` and `wagesForWorkAbroad` (remuneration for employment
exercised abroad, not in `wages`), `taxResident` (false: taxed as a non-resident on the employment income) and
`departureDate` (the day the adult ceases to be resident; holdings in `assets[]` with `cost` and `stakeBp`). Each
rule below is the statute's; a line without these keys books nothing here, so
every output is byte-identical (cover/CXX/compat/es.txt). The income tax effect is the 1.x income tax with the
adjusted wages less the 1.x income tax without (stacked), plus a flat-rate tax where the statute replaces the scale.

**Spain.** TRLIRNR (RDLeg. 5/2004) art. 24.1 and 25.1 a): a non-resident without a permanent establishment is
taxed on the gross employment income at 24 %, 19 % for residents of another EU or EEA state. A declared
`employerPensionContribution` attributable to the Spanish employment is added at its full value, before any
employer-borne advance tax (LIRPF arts. 17.1 e) and 43.1.1.º e)). LIRPF art. 95 bis: a
taxpayer resident for at least ten of the fifteen years before ceasing to be resident, holding shares worth more than
EUR 4,000,000 in total, or more than EUR 1,000,000 in an entity of which more than 25 % is held, includes the gain on
them at market value in the savings base of the last year of residence (art. 66, 76: 19 % to EUR 6,000, 21 % to
EUR 50,000, 23 % to EUR 200,000, 27 % to EUR 300,000, 30 % above).
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-/

namespace EsGlobal.CxxConcepts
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

def withoutEmployment (c : HouseholdLine) (i : Nat) (w : Int) : HouseholdLine :=
  let c' := withWages c i (-w)
  let as := TaxKernel.K.«adults».arr c'.raw
  if i < as.size then
    { c' with raw := c'.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«employerPensionContribution».name (toJson (0 : Int)))) }
  else c'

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

def inboundFor (cc : String) (rs : Rules) (year : Int) (a : Json) (w : Int) : Option Inbound :=
  match optInt a [TaxKernel.K.«yearsResident».name] with
  | none => none
  | some y =>
    let absent := (optInt a [TaxKernel.K.«yearsNonResidentBefore».name]).getD 1000
    let elected := (optBool a [TaxKernel.K.«inboundRegimeElected».name]).getD false
    rs.inbound.find? fun r =>
      decide (r.firstYear ≤ y) && decide (y < r.years) && decide (absent ≥ r.minAbsent)
      && decide (r.arrivalFrom ≤ year - y) && decide (year - y ≤ r.arrivalTo) && decide (w ≥ r.minWages)
      && (!r.election || elected || (decide (r.autoAbove ≥ 0) && decide (w > r.autoAbove)))
      && (!r.foreignersOnly || !isNational cc a)

def inboundCharges (cc : String) (rs : Rules) (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let c := g.household
  let child := c.children.any (fun k => decide (k.age < 18))
  let year : Int := (optInt g.raw [TaxKernel.K.«year».name]).getD ((optInt c.raw [TaxKernel.K.«year».name]).getD 2025)
  (adultsJ g).zipIdx.filterMap fun (a, i) =>
    let w := ((c.adults[i]?).map (·.wages)).getD 0
    match inboundFor cc rs year a w with
    | none => none
    | some r =>
      let part := max 0 (min (max 0 w) (r.part (max 0 w) child))
      let base := jsonIncomeTax (pit args c)
      let d := jsonIncomeTax (pit args (withWages c i (-part))) - base + (if r.kind == .flat then mulBp part r.flatBp else 0)
      let note := if (optInt a [TaxKernel.K.«yearsNonResidentBefore».name]).isNone then "; yearsNonResidentBefore not given: taken as met" else ""
      some (flatCharge .pit s!"{r.name} (adult {i + 1})" d (base := part) (statute := r.statute ++ note))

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
      let gross := w + max 0 ((optInt a [TaxKernel.K.«employerPensionContribution».name]).getD 0) -- TRLIRNR art. 24.1; LIRPF art. 43.1.1.º e): «Por su importe».
      let scale := jsonIncomeTax (pit args c) - jsonIncomeTax (pit args (withoutEmployment c i w))
      let alt := decide (n.altBp ≥ 0) && n.altStates.contains ((optStr a [TaxKernel.K.«residenceCountry».name]).getD "")
      let t := match n.kind with
        | .flat bp => mulBp (max 0 (gross - n.deduction)) (if alt then n.altBp else bp)
        | .atLeast bp => max scale (mulBp gross bp)
        | .bands bs => bandsTax bs gross
      let reconciliation := s!"; ajuste: cuota del trabajo {t} EUR menos cuota ordinaria del trabajo ya incluida {scale} EUR; no es una retención ni una devolución" -- TRLIRNR arts. 25–26: the signed difference is not a payment on account.
      some (flatCharge .pit s!"{n.name} (adult {i + 1})" (t - scale) (base := gross) (statute := n.statute ++ reconciliation))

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
        let yrs := (optInt a [TaxKernel.K.«yearsResident».name]).getD 1000
        let hs := (g.assets.zipIdx.filter fun (x, k) => x.person == i && e.kinds.contains x.kind
            && (decide (e.minStakeBp < 0) || decide ((optInt (ra.getD k Json.null) [TaxKernel.K.«stakeBp».name]).getD 0 ≥ e.minStakeBp))).map
          fun (x, k) => (x.value, (optInt (ra.getD k Json.null) [TaxKernel.K.«cost».name]).getD x.value, (optInt (ra.getD k Json.null) [TaxKernel.K.«stakeBp».name]).getD 0)
        let total := hs.foldl (fun s (v, _, _) => s + v) 0
        let gain := hs.foldl (fun s (v, co, _) => s + max 0 (v - co)) 0
        let big := (decide (e.minTotalValue < 0) && decide (e.orStakeBp < 0)) || (decide (e.minTotalValue ≥ 0) && decide (total > e.minTotalValue))
          || (decide (e.orStakeBp ≥ 0) && hs.any (fun (v, _, s) => decide (s ≥ e.orStakeBp) && decide (v > e.orValue)))
        if !(decide (yrs ≥ e.minYears)) || !big || !(decide (gain > e.minTotalGain)) || gain == 0 then none else
        let t := match e.kind with
          | .flat bp => mulBp gain bp
          | .bands bs => bandsTax bs gain
          | .ordinary incl => jsonIncomeTax (pit args (withWages c i (mulBp gain incl))) - jsonIncomeTax (pit args c)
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

def nr (_yr : String) : NonResident :=
  { name := "IRNR: rendimientos del trabajo (TRLIRNR art. 24, 25)", statute := "TRLIRNR arts. 13.1 c), 24.1, 25.1 a); LIRPF arts. 17.1 e), 43.1.1.º e) (gross employment income, including declared employer pension contributions)",
    kind := .flat 2400, altBp := 1900, altStates := ["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE", "IT", "LV", "LT", "LU", "MT", "NL", "PL", "PT", "RO", "SK", "SI", "SE", "IS", "NO", "LI"] }
def ex (_yr : String) : Exit :=
  { name := "Ganancias por cambio de residencia (LIRPF art. 95 bis)",
    statute := "LIRPF art. 95 bis (resident ten of the fifteen previous years; shares worth more than EUR 4,000,000, or more than EUR 1,000,000 with a stake above 25 %); savings scale art. 66, 76 (19-30 %)",
    kinds := [.listedShares, .unlistedShares], minYears := 10, minTotalValue := 4000000, orStakeBp := 2501, orValue := 1000000,
    kind := .bands [(0, 1900), (6000, 2100), (50000, 2300), (200000, 2700), (300000, 3000)] }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr), exit := some (ex _yr) }

def family (yr : String) (pit : List String → HouseholdLine → Json) : Family :=
  { name := "cross-border and time concepts (CXX)", covers := [],
    run := fun args g _ => if g.companyOnly then [] else
      let cs := inboundCharges "ES" (rules yr) pit args g ++ foreignWorkCharges (rules yr) pit args g
        ++ nonResidentCharges (rules yr) pit args g ++ exitCharges (rules yr) pit args g
      -- a year whose income tax is not modelled (the PIT line is null) books nothing here either
      if cs.isEmpty then [] else
      match pit args g.household with
      | .null => []
      | _ => cs }

def wrapModel (m : GlobalModel) : GlobalModel :=
  let rs := rules (toString m.year)
  { m with families := (m.families.map fun f => { f with run := fun a g p => f.run a (buyerAdjust rs (acqAdjust rs g)) p }) ++ [family (toString m.year) (bookedPit m)] }
def wrap (d : DatedModel) : DatedModel := { d with base := wrapModel d.base, years := d.years.map wrapModel }

end EsGlobal.CxxConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : EsGlobal.CxxConcepts.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : EsGlobal.CxxConcepts.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : EsGlobal.CxxConcepts.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : EsGlobal.CxxConcepts.mulBp 1 4999 = 0 := by decide
example : EsGlobal.CxxConcepts.mulBp 1 5001 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : EsGlobal.CxxConcepts.bandsTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : EsGlobal.CxxConcepts.bandsTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : EsGlobal.CxxConcepts.bandsTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, yearsNonResidentBefore is optional and, when not given, the regime's minimum absence is taken as met (the regime note says so), whatever the minimum)
#guard (EsGlobal.CxxConcepts.inboundFor "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, minAbsent := 999, part := fun w _ => w }] } : EsGlobal.CxxConcepts.Rules) 2026 (Lean.Json.mkObj [("yearsResident", Lean.toJson (0 : Int))]) 100).isSome
#guard (EsGlobal.CxxConcepts.inboundFor "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, minAbsent := 999, part := fun w _ => w }] } : EsGlobal.CxxConcepts.Rules) 2026 (Lean.Json.mkObj [("yearsResident", Lean.toJson (0 : Int)), ("yearsNonResidentBefore", Lean.toJson (3 : Int))]) 100).isNone
-- provenance: property (independent expected value: schema, a regime's relief may depend on 'a child under 18' (Inbound.part); with a stand-in income tax equal to the wages, relief of 1,000 for a household with a child is a charge of -1,000: a child aged 17 counts, one aged 18 does not)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":50000,\"yearsResident\":0}],\"children\":[{\"age\":17}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (EsGlobal.CxxConcepts.inboundCharges "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, part := fun _ child => if child then 1000 else 0 }] } : EsGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == [-1000]
    | .error _ => false)
  | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":50000,\"yearsResident\":0}],\"children\":[{\"age\":18}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (EsGlobal.CxxConcepts.inboundCharges "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, part := fun _ child => if child then 1000 else 0 }] } : EsGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == [0]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: schema, yearsResident is optional and, when absent, the exit rule's minimum residence is taken as met (Exit doc), whatever the minimum; gain 100,000 - 40,000 = 60,000 at 10 % = 6,000)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":50,\"wages\":0,\"departureDate\":\"2026-06-30\"}]},\"assets\":[{\"kind\":\"unlistedShares\",\"value\":100000,\"person\":0,\"cost\":40000}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (EsGlobal.CxxConcepts.exitCharges ({ exit := some { name := "t", statute := "t", kinds := [.unlistedShares], minYears := 999, kind := .flat 1000 } } : EsGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == [6000]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: schema, 3 years of residence given against a 999-year minimum: no exit charge)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":50,\"wages\":0,\"departureDate\":\"2026-06-30\",\"yearsResident\":3}]},\"assets\":[{\"kind\":\"unlistedShares\",\"value\":100000,\"person\":0,\"cost\":40000}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (EsGlobal.CxxConcepts.exitCharges ({ exit := some { name := "t", statute := "t", kinds := [.unlistedShares], minYears := 999, kind := .flat 1000 } } : EsGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == []
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: calendar, 15 Jan 2020 to 14 Mar 2021 is 13 whole months; the 14th completes on 15 Mar 2021)
#guard EsGlobal.CxxConcepts.monthsBetween "2020-01-15" "2021-03-14" == 13
#guard EsGlobal.CxxConcepts.monthsBetween "2020-01-15" "2021-03-15" == 14
-- provenance: property (independent expected value: calendar, ten years are 120 months)
#guard EsGlobal.CxxConcepts.monthsBetween "2016-07-01" "2026-07-01" == 120
-- provenance: property (independent expected value: calendar, an end date before the start has no whole month (documented as 0))
#guard EsGlobal.CxxConcepts.monthsBetween "2025-06-30" "2025-06-01" == 0
-- provenance: property (independent expected value: schema, dates are YYYY-MM-DD; another form is unreadable (documented as 0))
#guard EsGlobal.CxxConcepts.monthsBetween "2025-6-1" "2026-01-01" == 0
#guard EsGlobal.CxxConcepts.monthsBetween "2025-01-01" "2026-6-1" == 0
-- B1 helper tests: end

-- B10 2026 figures: begin (TRLIRNR art. 25.1 a; LIRPF arts. 66, 76, 95 bis; texts law/trlirnr_boe_20261211.txt, law/lirpf_boe_20261211.html)
namespace EsGlobal.CxxConcepts.B10
open Lean
private def zeroPit : List String → HouseholdLine → Json := fun _ _ => Json.mkObj [("incomeTax", toJson (0 : Int))]
private def nrDue (cc : String) : List Int :=
  match Json.parse ("{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":34567,\"taxResident\":false,\"residenceCountry\":\"" ++ cc ++ "\"}]}}") with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (nonResidentCharges (rules "2026") zeroPit [] g).map (·.due)
    | .error _ => [])
  | .error _ => []
private def exDue (yrs value cost stake : Int) : List Int :=
  match Json.parse ("{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":50,\"wages\":0,\"departureDate\":\"2026-06-30\",\"yearsResident\":" ++ toString yrs ++ "}]},\"assets\":[{\"kind\":\"unlistedShares\",\"value\":" ++ toString value ++ ",\"person\":0,\"cost\":" ++ toString cost ++ ",\"stakeBp\":" ++ toString stake ++ "}]}") with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (exitCharges (rules "2026") zeroPit [] g).map (·.due)
    | .error _ => [])
  | .error _ => []
private def exBands : List (Int × Int) := match (ex "2026").kind with | .bands bs => bs | _ => []
-- provenance: statute (TRLIRNR art. 25.1 a): «a) Con carácter general el 24 por 100. No obstante, el tipo de gravamen será el 19 por ciento cuando se trate de contribuyentes residentes en otro Estado miembro de la Unión Europea o del Espacio Económico Europeo». Wages 34,567, income tax stand-in 0: FR 34,567 x 19 % = 6,567.73 -> 6,568; US 34,567 x 24 % = 8,296.08 -> 8,296
#guard nrDue "FR" == [6568]
#guard nrDue "NO" == [6568]
#guard nrDue "US" == [8296]
-- provenance: statute (LIRPF art. 66.1, 76: savings scale 2026 state + regional halves 9.5+9.5 / 10.5+10.5 / 11.5+11.5 / 13.5+13.5 / 15+15 %, bands 6,000 / 50,000 / 200,000 / 300,000). Hand: 6,003 = 6,000 x 19 % 1,140 + 3 x 21 % 0.63 -> 1 = 1,141; 50,003 = 1,140 + 44,000 x 21 % 9,240 + 3 x 23 % -> 1 = 10,381; 200,002 = 10,380 + 150,000 x 23 % 34,500 + 2 x 27 % -> 1 = 44,881; 300,002 = 44,880 + 27,000 + 2 x 30 % -> 1 = 71,881; 345,678 = 71,880 + 45,678 x 30 % 13,703.4 -> 13,703 = 85,583
#guard bandsTax exBands 6003 == 1141
#guard bandsTax exBands 50003 == 10381
#guard bandsTax exBands 200002 == 44881
#guard bandsTax exBands 300002 == 71881
#guard bandsTax exBands 345678 == 85583
-- provenance: statute (LIRPF art. 95 bis.1 and .3: «hubieran tenido su residencia fiscal en España durante al menos diez de los quince períodos impositivos anteriores»; «el valor de mercado de las acciones o participaciones ... exceda, conjuntamente, de 4.000.000 de euros» or «el porcentaje de participación en la entidad sea superior al 25 por ciento, siempre que el valor de mercado de las acciones o participaciones ... exceda de 1.000.000 de euros»). 10 years and EUR 4,000,001 (gain 4,000,001 - 3,654,323 = 345,678 -> 85,583); 9 years none; EUR 4,000,000 with stake 25 % none; EUR 1,000,001 with stake 25.01 % charged (gain 345,678 -> 85,583); stake exactly 25 % or value exactly 1,000,000 none
#guard exDue 10 4000001 3654323 0 == [85583]
#guard exDue 9 4000001 3654323 0 == []
#guard exDue 10 4000000 3654322 2500 == []
#guard exDue 10 1000001 654323 2501 == [85583]
#guard exDue 10 1000001 654323 2500 == []
#guard exDue 10 1000000 654322 2501 == []
end EsGlobal.CxxConcepts.B10
-- B10 2026 figures: end
