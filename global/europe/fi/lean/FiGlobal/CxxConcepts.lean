import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# FI: cross-border and time concepts (CXX; optional inputs, absent by default)

Concept keys of the input registry (`"by": "CXX"`, `"concept": true`), read on each adult of a household line:
`yearsResident` (tax years since the adult became resident, 0 = the year of arrival), `yearsNonResidentBefore`
(consecutive tax years of non-residence before that), `inboundRegimeElected` (the adult applied for a regime that
needs an application or a ruling), `daysOutsideCountry` and `wagesForWorkAbroad` (remuneration for employment
exercised abroad, not in `wages`), `taxResident` (false: taxed as a non-resident on the employment income) and
`departureDate` (the day the adult ceases to be resident; holdings in `assets[]` with `cost` and `stakeBp`). Each
rule below is the statute's; a line without these keys books nothing here, so
every output is byte-identical (cover/CXX/compat/fi.txt). The income tax effect is the 1.x income tax with the
adjusted wages less the 1.x income tax without (stacked), plus a flat-rate tax where the statute replaces the scale.

**FI.** Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
**Finland.** Laki rajoitetusti verovelvollisen tulon verottamisesta (627/1978) 7 § 1 mom. 1 kohta: 35 % source tax on the wages of a non-resident, after deducting EUR 510 a month (6 §). Tuloverolaki 77 § (ulkomaantyötulo): pay for work abroad is exempt when the work abroad lasts at least six months (stays in Finland at most six days a month on average; taken as met; progression not modelled).
-/

namespace FiGlobal.CxxConcepts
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
def optPosNum (j : Json) (ks : List String) : Bool :=
  ks.any fun k => match j.getObjVal? k with
    | .ok (.num n) => n.mantissa > 0
    | _ => false
def jsonEmployeeSocial (j : Json) : Int :=
  isum (((legacyCharges j).filter (·.oecd == .sscEmployee)).map (·.due))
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
    let as := adultsJ g
    let adds := as.zipIdx.filterMap fun (a, i) =>
      match optInt a [TaxKernel.K.«wagesForWorkAbroad».name] with
      | none => none
      | some fw => if fw == 0 then none else
        let days := (optInt a [TaxKernel.K.«daysOutsideCountry».name]).getD 0
        let ex0 := if days ≥ f.minDays then mulBp (max 0 fw) f.exemptBp else 0
        let ex := if let some c := f.cap.filter (0 ≤ ·) then min ex0 c else ex0
        some (i, max 0 fw - ex)
    if adds.isEmpty then [] else
    let pitBase := pit args c
    let c' := adds.foldl (fun acc (i, d) => withWages acc i d) c
    let pitC' := pit args c'
    let pitCharge := flatCharge .pit s!"{f.name}: remuneration for work abroad (taxable part)"
      (jsonIncomeTax pitC' - jsonIncomeTax pitBase) (base := adds.foldl (fun s (_, d) => s + d) 0) (statute := f.statute)
    -- National Finland, 2025/2026. Sairausvakuutuslaki (1224/2004) 18:14 § (22.12.2005/1113):
    -- "Sairausvakuutuksen sairaanhoitomaksu määrätään vakuutetun kunnallisverotuksen verotettavan tulon perusteella,
    --  ellei tässä laissa toisin säädetä." Official https://www.finlex.fi/fi/lainsaadanto/2004/1224,
    -- fetched 2026-11-30, SHA256 ff0bc051871889a0250600462a46a8ecf5135ddb90aaf1c0c3761fa25f82f7b1.
    -- Conditions: (1) insured in Finland for health insurance: input flag (confirmed positive
    -- fiForeignHealthInsuranceWages, fiEmployeeHealthInsuranceAssessmentBase, or socialContributionAssessmentBase);
    -- (2) taxable foreign wages included in municipal taxable income (d > 0, i.e. < 183 days under TVL 77 §):
    -- modelled via stacked employee social-contribution delta (daily/TyEL/unemployment bases are fixed before
    -- stacking, so the delta is the medical-contribution increment);
    -- (3) TVL 77 § exempt-income vakuutuspalkka medical base (SVL 18:18 §, d = 0): not modelled here.
    let healthAdds := adds.filter fun (i, d) =>
      d > 0 && optPosNum (as.getD i Json.null)
        ["fiForeignHealthInsuranceWages", "fiEmployeeHealthInsuranceAssessmentBase", "socialContributionAssessmentBase"]
    if (c.year != 2025 && c.year != 2026) || healthAdds.isEmpty then [pitCharge] else
    let pitMed' := if healthAdds == adds then pitC' else
      pit args (healthAdds.foldl (fun acc (i, d) => withWages acc i d) c)
    let dSoc := jsonEmployeeSocial pitMed' - jsonEmployeeSocial pitBase
    if dSoc == 0 then [pitCharge] else
    [pitCharge,
     flatCharge .sscEmployee "Sairausvakuutuksen sairaanhoitomaksu (SVL 18:14): remuneration for work abroad (insured in Finland)"
       dSoc (base := healthAdds.foldl (fun s (_, d) => s + d) 0) (level := .social)
       (statute := "Sairausvakuutuslaki 1224/2004 18:14 (22.12.2005/1113)")]

def nonResidentCharges (rs : Rules) (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.nonResident with
  | none => []
  | some n =>
    let c := g.household
    (adultsJ g).zipIdx.filterMap fun (a, i) =>
      -- 30 Nov 2026 (N1), tax year 2026 on: the household key `resident` (false = non-resident) reaches this rule as
      -- `taxResident` does; 2025 lines keep reading `taxResident` only
      let yrN1 : Int := (optInt g.raw [TaxKernel.K.«year».name]).getD ((optInt c.raw [TaxKernel.K.«year».name]).getD 2025)
      if (optBool a [TaxKernel.K.«taxResident».name]) != some false && !(decide (yrN1 >= 2026) && (optBool a [TaxKernel.K.«resident».name]) == some false) then none else
      let w := max 0 (((c.adults[i]?).map (·.wages)).getD 0)
      let scale := jsonIncomeTax (pit args c) - jsonIncomeTax (pit args (withWages c i (-w)))
      let alt := decide (n.altBp ≥ 0) && n.altStates.contains ((optStr a [TaxKernel.K.«residenceCountry».name]).getD "")
      let t := match n.kind with
        | .flat bp => mulBp (max 0 (w - n.deduction)) (if alt then n.altBp else bp)
        | .atLeast bp => max scale (mulBp w bp)
        | .bands bs => bandsTax bs w
      some (flatCharge .pit s!"{n.name} (adult {i + 1})" (t - scale) (base := w) (statute := n.statute))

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
  { name := "Lähdevero palkasta (lähdeverolaki 7 §)", statute := "Laki rajoitetusti verovelvollisen tulon verottamisesta 627/1978, 7 § 1 mom. 1 kohta (35 %), EUR 510 a month deducted",
    kind := .flat 3500, deduction := 6120 }
def fw (_yr : String) : ForeignWork :=
  { name := "Kuuden kuukauden sääntö (TVL 77 §)",
    statute := "Tuloverolaki 77 § (pay for work abroad of at least six months exempt)",
    minDays := 183 }
/-! ## Key employee: no health insurance contribution (tab movers, 1 Dec 2026)
Vero, Taxation of key employees (detailed guidance 106825, 3.2): "No health insurance contribution of the insured
individual is collected from the employee"; the other statutory social insurance contributions (TyEL pension,
unemployment insurance) are paid normally. The ordinary line charges the medical care contribution (sairaanhoitomaksu,
SVL 1224/2004 18:14, in employeeSocial) and the daily allowance contribution (päivärahamaksu, SVL 18:15: 0.88 % of
wages from EUR 17,255 in 2026; 0.84 % from EUR 16,862 in 2025); for an adult under the key-employee rule both are
taken off here. -/
def personCents (j : Json) (i : Nat) (k : String) : Int :=
  match j.getObjVal? TaxKernel.K.«detail».name with
  | .ok d => match d.getObjVal? TaxKernel.K.«persons».name with
    | .ok (.arr ps) => (optInt (ps.getD i Json.null) [k]).getD 0
    | _ => 0
  | .error _ => 0

def keyHealthCharges (rs : Rules) (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let c := g.household
  let year : Int := (optInt g.raw [TaxKernel.K.«year».name]).getD ((optInt c.raw [TaxKernel.K.«year».name]).getD 2025)
  if rs.inbound.isEmpty || (year != 2025 && year != 2026) then [] else
  let j := pit args c
  (adultsJ g).zipIdx.filterMap fun (a, i) =>
    let w := ((c.adults[i]?).map (·.wages)).getD 0
    match inboundFor "FI" rs year a w with
    | none => none
    | some _ =>
      let med := (personCents j i "medicalCents" + 50) / 100
      let daily := if year == 2026 then (if w ≥ 17255 then mulBp w 88 else 0) else (if w ≥ 16862 then mulBp w 84 else 0)
      let h := med + daily
      if h == 0 then none else
      some (flatCharge .sscEmployee s!"Avainhenkilö: ei sairausvakuutusmaksua (adult {i + 1})" (-h) (base := w) (level := .social)
        (statute := "Vero, Taxation of key employees (106825) 3.2: no health insurance contribution of the insured is collected; Sairausvakuutuslaki 1224/2004 18:14 (sairaanhoitomaksu), 18:15 (päivärahamaksu 0.88 % in 2026)"))

def rules (_yr : String) : Rules :=
  { acq := [],
    inbound := [
      { name := "Avainhenkilön lähdevero (laki ulkomailta tulevan palkansaajan lähdeverosta 1551/1995)",
        statute := "Laki ulkomailta tulevan palkansaajan lähdeverosta (1551/1995) as amended for 2026: key-employee pay taxed at source at 25 % (32 % to 2025), final, no deductions; cash pay at least EUR 5,800 a month; not resident in Finland in the five previous calendar years; at most 84 months (60 for a Finnish citizen); applied for within 90 days of starting work (vero.fi, key employees; tab movers, 1 Dec 2026)",
        years := 7, minAbsent := 5, minWages := 69600, election := true, kind := .flat, flatBp := 2500, part := fun w _ => w }],
    nonResident := some (nr _yr),
    foreignWork := some (fw _yr) }

def family (yr : String) (pit : List String → HouseholdLine → Json) : Family :=
  { name := "cross-border and time concepts (CXX)", covers := [],
    run := fun args g _ => if g.companyOnly then [] else
      let cs := inboundCharges "FI" (rules yr) pit args g ++ foreignWorkCharges (rules yr) pit args g
        ++ nonResidentCharges (rules yr) pit args g ++ exitCharges (rules yr) pit args g
        ++ keyHealthCharges (rules yr) pit args g
      -- a year whose income tax is not modelled (the PIT line is null) books nothing here either
      if cs.isEmpty then [] else
      match pit args g.household with
      | .null => []
      | _ => cs }

def wrapModel (m : GlobalModel) : GlobalModel :=
  let rs := rules (toString m.year)
  { m with families := (m.families.map fun f => { f with run := fun a g p => f.run a (buyerAdjust rs (acqAdjust rs g)) p }) ++ [family (toString m.year) m.pit] }
def wrap (d : DatedModel) : DatedModel := { d with base := wrapModel d.base, years := d.years.map wrapModel }

end FiGlobal.CxxConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : FiGlobal.CxxConcepts.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : FiGlobal.CxxConcepts.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : FiGlobal.CxxConcepts.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : FiGlobal.CxxConcepts.mulBp 1 4999 = 0 := by decide
example : FiGlobal.CxxConcepts.mulBp 1 5001 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : FiGlobal.CxxConcepts.bandsTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : FiGlobal.CxxConcepts.bandsTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : FiGlobal.CxxConcepts.bandsTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, yearsNonResidentBefore is optional and, when not given, the regime's minimum absence is taken as met (the regime note says so), whatever the minimum)
#guard (FiGlobal.CxxConcepts.inboundFor "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, minAbsent := 999, part := fun w _ => w }] } : FiGlobal.CxxConcepts.Rules) 2026 (Lean.Json.mkObj [("yearsResident", Lean.toJson (0 : Int))]) 100).isSome
#guard (FiGlobal.CxxConcepts.inboundFor "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, minAbsent := 999, part := fun w _ => w }] } : FiGlobal.CxxConcepts.Rules) 2026 (Lean.Json.mkObj [("yearsResident", Lean.toJson (0 : Int)), ("yearsNonResidentBefore", Lean.toJson (3 : Int))]) 100).isNone
-- provenance: property (independent expected value: schema, a regime's relief may depend on 'a child under 18' (Inbound.part); with a stand-in income tax equal to the wages, relief of 1,000 for a household with a child is a charge of -1,000: a child aged 17 counts, one aged 18 does not)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":50000,\"yearsResident\":0}],\"children\":[{\"age\":17}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (FiGlobal.CxxConcepts.inboundCharges "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, part := fun _ child => if child then 1000 else 0 }] } : FiGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == [-1000]
    | .error _ => false)
  | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":50000,\"yearsResident\":0}],\"children\":[{\"age\":18}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (FiGlobal.CxxConcepts.inboundCharges "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, part := fun _ child => if child then 1000 else 0 }] } : FiGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == [0]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: schema, yearsResident is optional and, when absent, the exit rule's minimum residence is taken as met (Exit doc), whatever the minimum; gain 100,000 - 40,000 = 60,000 at 10 % = 6,000)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":50,\"wages\":0,\"departureDate\":\"2026-06-30\"}]},\"assets\":[{\"kind\":\"unlistedShares\",\"value\":100000,\"person\":0,\"cost\":40000}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (FiGlobal.CxxConcepts.exitCharges ({ exit := some { name := "t", statute := "t", kinds := [.unlistedShares], minYears := 999, kind := .flat 1000 } } : FiGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == [6000]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: schema, 3 years of residence given against a 999-year minimum: no exit charge)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":50,\"wages\":0,\"departureDate\":\"2026-06-30\",\"yearsResident\":3}]},\"assets\":[{\"kind\":\"unlistedShares\",\"value\":100000,\"person\":0,\"cost\":40000}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (FiGlobal.CxxConcepts.exitCharges ({ exit := some { name := "t", statute := "t", kinds := [.unlistedShares], minYears := 999, kind := .flat 1000 } } : FiGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == []
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: calendar, 15 Jan 2020 to 14 Mar 2021 is 13 whole months; the 14th completes on 15 Mar 2021)
#guard FiGlobal.CxxConcepts.monthsBetween "2020-01-15" "2021-03-14" == 13
#guard FiGlobal.CxxConcepts.monthsBetween "2020-01-15" "2021-03-15" == 14
-- provenance: property (independent expected value: calendar, ten years are 120 months)
#guard FiGlobal.CxxConcepts.monthsBetween "2016-07-01" "2026-07-01" == 120
-- provenance: property (independent expected value: calendar, an end date before the start has no whole month (documented as 0))
#guard FiGlobal.CxxConcepts.monthsBetween "2025-06-30" "2025-06-01" == 0
-- provenance: property (independent expected value: schema, dates are YYYY-MM-DD; another form is unreadable (documented as 0))
#guard FiGlobal.CxxConcepts.monthsBetween "2025-6-1" "2026-01-01" == 0
#guard FiGlobal.CxxConcepts.monthsBetween "2025-01-01" "2026-6-1" == 0
-- B1 helper tests: end
