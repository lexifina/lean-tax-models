import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# SE: cross-border and time concepts (CXX; optional inputs, absent by default)

Concept keys of the input registry (`"by": "CXX"`, `"concept": true`), read on each adult of a household line:
`yearsResident` (tax years since the adult became resident, 0 = the year of arrival), `yearsNonResidentBefore`
(consecutive tax years of non-residence before that), `inboundRegimeElected` (the adult applied for a regime that
needs an application or a ruling), `daysOutsideCountry` and `wagesForWorkAbroad` (remuneration for employment
exercised abroad, not in `wages`), `taxResident` (false: taxed as a non-resident on the employment income) and
`departureDate` (the day the adult ceases to be resident; holdings in `assets[]` with `cost` and `stakeBp`). Each
rule below is the statute's; a line without these keys books nothing here, so
every output is byte-identical (cover/CXX/compat/se.txt). The income tax effect is the 1.x income tax with the
adjusted wages less the 1.x income tax without (stacked), plus a flat-rate tax where the statute replaces the scale.

**Sweden.** Inkomstskattelagen (1999:1229) 11 kap. 22 § (Lag 2024:1131): experts, researchers and other key persons
who are not Swedish citizens and were not resident in Sweden in any of the five calendar years before the work began
(stay intended for at most seven years); the conditions are met when the pay exceeds 1.5 times the prisbasbelopp a
month (2025: 58,800 kr; 2026: 59,200 kr), otherwise on Forskarskattenämnden's decision (`inboundRegimeElected`);
23 §: 25 % of the pay is not taxed, for at most seven years. IL 3 kap. 9–12 §§: foreign employment income is
exempt under the first paragraph only when `seForeignWorkExemptionEligible` declares all its conditions for the full
foreign wage, including lawful taxation abroad, the qualifying employment stay and interruptions, and exclusions.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-/

namespace SeGlobal.CxxConcepts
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

/-- Set the internal employee-pension wage base without changing taxable employment wages. -/
def withEmployeePensionWages (c : HouseholdLine) (i : Nat) (w : Int) : HouseholdLine :=
  { c with raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name
                    (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«__seEmployeePensionWages».name (toJson w))) else c.raw }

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

/-- Foreign remuneration: the declared eligible share is exempt (IL 3 kap. 9–12 §§); the rest is taxed as wages. -/
structure ForeignWork where
  name : String
  statute : String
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

/-- Employee coverage is separate from employer contribution relief. The explicit employee fact wins;
a full employer-eligibility declaration or a declared short posting supplies coverage otherwise. -/
def foreignEmployeeCovered (a : Json) : Bool :=
  match optBool a [TaxKernel.K.«seForeignEmployeePensionCovered».name] with
  | some b => b
  | none => (optBool a [TaxKernel.K.«seForeignWorkSscEligible».name] == some true) ||
      (optBool a [TaxKernel.K.«sePostingBySwedishEmployerExpectedMaxOneYear».name] == some true)

/-- Route taxable foreign employment wages and covered employee-pension wages into the PIT household
so `OutGlobal.pit` (including `employeeSocial`) and `pitChargesFor` reflect Lag (1994:1744) 2–4 §§,
SFB 6 kap. 4 § & 59 kap. 8, 34 §§, and IL 3 kap. 9–12 §§ directly. -/
def routeForeignWork (rs : Rules) (c : HouseholdLine) (g : CanonGlobal) : HouseholdLine :=
  if g.companyOnly then c else
  match rs.foreignWork with
  | none => c
  | some f =>
    let adds := (adultsJ g).zipIdx.filterMap fun (a, i) =>
      match optInt a [TaxKernel.K.«wagesForWorkAbroad».name] with
      | none => none
      | some fw => if fw == 0 then none else
        -- IL 3 kap. 9–12 §§: a day count does not establish the complete statutory conditions.
        let eligible := optBool a [TaxKernel.K.«seForeignWorkExemptionEligible».name] == some true
        let ex0 := if eligible then mulBp (max 0 fw) f.exemptBp else 0
        let ex := if let some c := f.cap.filter (0 ≤ ·) then min ex0 c else ex0
        let taxable := max 0 fw - ex
        let domestic := (((c.adults[i]?).map (·.wages)).getD 0)
        let oldFeeWages := min (max 0 domestic) (max 0 ((optInt a [TaxKernel.K.«__seEmployeePensionWages».name]).getD domestic))
        -- SFB 59 kap. 34 § and Lag (1994:1744) 3 §: covered employment may be income-tax exempt.
        let feeWages := oldFeeWages + (if foreignEmployeeCovered a then max 0 fw else 0)
        some (i, taxable, feeWages)
    if adds.isEmpty then c else
    adds.foldl (fun acc (i, d, w) => withEmployeePensionWages (withWages acc i d) i w) c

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

def pbb (yr : String) : Int := if yr == "2026" then 59200 else 58800
def fw (_yr : String) : ForeignWork :=
  { name := "Sexmånadersregeln (IL 3 kap. 9 §)",
      statute := "Inkomstskattelagen 3 kap. 9–12 §§: foreign employment exemption when all first-paragraph conditions are declared for the full income" }
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Skattelättnad för utländska nyckelpersoner (IL 11 kap. 22-23 §§)",
        statute := s!"Inkomstskattelagen 11 kap. 22 § (not a Swedish citizen; not resident in the five previous calendar years; at most seven years; met above 1.5 x prisbasbelopp a month = {pbb _yr * 18} kr a year, else on Forskarskattenämndens decision), 23 § (25 % of the pay not taxed)",
        years := 7, minAbsent := 5, election := true, autoAbove := pbb _yr * 18, foreignersOnly := true,
        part := fun w _ => mulBp w 2500 }],
    foreignWork := some (fw _yr) }

def family (yr : String) (pit : List String → HouseholdLine → Json) : Family :=
  { name := "cross-border and time concepts (CXX)", covers := [],
    run := fun args g _ => if g.companyOnly then [] else
      let cs := inboundCharges "SE" (rules yr) pit args g
        ++ nonResidentCharges (rules yr) pit args g ++ exitCharges (rules yr) pit args g
      -- a year whose income tax is not modelled (the PIT line is null) books nothing here either
      if cs.isEmpty then [] else
      match pit args g.household with
      | .null => []
      | _ => cs }

/-- IL 3 kap. 9–13 §§: partial foreign taxation, the one-year and special ship rules, and changed circumstances
are not determined by a single wage or day count. A missing declaration leaves eligibility unread. -/
def foreignWorkNotes (g : CanonGlobal) : List String :=
  let adults := adultsJ g
  let hasForeign := adults.any fun a => decide (((optInt a [TaxKernel.K.«wagesForWorkAbroad».name]).getD 0) > 0)
  let missing := adults.any fun a =>
    decide (((optInt a [TaxKernel.K.«wagesForWorkAbroad».name]).getD 0) > 0) &&
      (optBool a [TaxKernel.K.«seForeignWorkExemptionEligible».name]).isNone
  let coverageUnknown := adults.any fun a =>
    decide (((optInt a [TaxKernel.K.«wagesForWorkAbroad».name]).getD 0) > 0) &&
      (optBool a [TaxKernel.K.«seForeignEmployeePensionCovered».name]).isNone &&
      (optBool a [TaxKernel.K.«seForeignWorkSscEligible».name] != some true ||
       optBool a [TaxKernel.K.«seForeignWorkExemptionEligible».name] == some true)
  -- Lag (1994:1744) 3 §: the tax-liability condition's scope for exempt employment needs confirmation.
  let exemptFeeUnresolved := adults.any fun a =>
    decide (((optInt a [TaxKernel.K.«wagesForWorkAbroad».name]).getD 0) > 0) &&
      optBool a [TaxKernel.K.«seForeignWorkExemptionEligible».name] == some true &&
      optBool a [TaxKernel.K.«seForeignEmployeePensionCovered».name] != some false
  let otherUnresolved := adults.any fun a =>
    decide (((optInt a [TaxKernel.K.«wagesForWorkAbroad».name]).getD 0) > 0) &&
      (optBool a [TaxKernel.K.«taxResident».name] == some false || decide (((optInt a [TaxKernel.K.«wages».name]).getD 0) < 0))
  if !hasForeign then [] else
    ["Foreign work: partial foreign taxation, one-year and special ship rules, and changed circumstances are not modelled (IL 3 kap. 9–13 §§).",
     "gross/net: wagesForWorkAbroad is not automatically included in gross resources; totals are incomplete unless the income is separately represented (grade C)."] ++
    (if missing then ["1100: foreign-work exemption eligibility is not stated; foreign remuneration is treated as taxable pending confirmation (grade C)."] else []) ++
    (if coverageUnknown || exemptFeeUnresolved || otherUnresolved then [
      "2100: foreign employee pension coverage or the fee on tax-exempt employment is incomplete; the contribution is provisional (grade C).",
      "1100: the related foreign employee pension-fee credit is incomplete; the tax total is provisional (grade C)."] else [])

def wrapModel (m : GlobalModel) : GlobalModel :=
  let rs := rules (toString m.year)
  { m with route := fun g => routeForeignWork rs (m.route g) g,
           families := (m.families.map fun f => { f with run := fun a g p => f.run a (buyerAdjust rs (acqAdjust rs g)) p }) ++ [family (toString m.year) m.pit],
           unsupported := fun a g => m.unsupported a g ++ foreignWorkNotes g }
def wrap (d : DatedModel) : DatedModel := { d with base := wrapModel d.base, years := d.years.map wrapModel }

end SeGlobal.CxxConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : SeGlobal.CxxConcepts.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : SeGlobal.CxxConcepts.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : SeGlobal.CxxConcepts.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : SeGlobal.CxxConcepts.mulBp 1 4999 = 0 := by decide
example : SeGlobal.CxxConcepts.mulBp 1 5001 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : SeGlobal.CxxConcepts.bandsTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : SeGlobal.CxxConcepts.bandsTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : SeGlobal.CxxConcepts.bandsTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, yearsNonResidentBefore is optional and, when not given, the regime's minimum absence is taken as met (the regime note says so), whatever the minimum)
#guard (SeGlobal.CxxConcepts.inboundFor "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, minAbsent := 999, part := fun w _ => w }] } : SeGlobal.CxxConcepts.Rules) 2026 (Lean.Json.mkObj [("yearsResident", Lean.toJson (0 : Int))]) 100).isSome
#guard (SeGlobal.CxxConcepts.inboundFor "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, minAbsent := 999, part := fun w _ => w }] } : SeGlobal.CxxConcepts.Rules) 2026 (Lean.Json.mkObj [("yearsResident", Lean.toJson (0 : Int)), ("yearsNonResidentBefore", Lean.toJson (3 : Int))]) 100).isNone
-- provenance: property (independent expected value: schema, a regime's relief may depend on 'a child under 18' (Inbound.part); with a stand-in income tax equal to the wages, relief of 1,000 for a household with a child is a charge of -1,000: a child aged 17 counts, one aged 18 does not)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":50000,\"yearsResident\":0}],\"children\":[{\"age\":17}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (SeGlobal.CxxConcepts.inboundCharges "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, part := fun _ child => if child then 1000 else 0 }] } : SeGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == [-1000]
    | .error _ => false)
  | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":50000,\"yearsResident\":0}],\"children\":[{\"age\":18}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (SeGlobal.CxxConcepts.inboundCharges "ZZ" ({ inbound := [{ name := "t", statute := "t", years := 5, part := fun _ child => if child then 1000 else 0 }] } : SeGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == [0]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: schema, yearsResident is optional and, when absent, the exit rule's minimum residence is taken as met (Exit doc), whatever the minimum; gain 100,000 - 40,000 = 60,000 at 10 % = 6,000)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":50,\"wages\":0,\"departureDate\":\"2026-06-30\"}]},\"assets\":[{\"kind\":\"unlistedShares\",\"value\":100000,\"person\":0,\"cost\":40000}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (SeGlobal.CxxConcepts.exitCharges ({ exit := some { name := "t", statute := "t", kinds := [.unlistedShares], minYears := 999, kind := .flat 1000 } } : SeGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == [6000]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: schema, 3 years of residence given against a 999-year minimum: no exit charge)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":50,\"wages\":0,\"departureDate\":\"2026-06-30\",\"yearsResident\":3}]},\"assets\":[{\"kind\":\"unlistedShares\",\"value\":100000,\"person\":0,\"cost\":40000}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (SeGlobal.CxxConcepts.exitCharges ({ exit := some { name := "t", statute := "t", kinds := [.unlistedShares], minYears := 999, kind := .flat 1000 } } : SeGlobal.CxxConcepts.Rules) (fun _ c => Lean.Json.mkObj [("incomeTax", Lean.toJson (c.adults.foldl (fun s a => s + a.wages) 0))]) [] g).map (·.due) == []
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: calendar, 15 Jan 2020 to 14 Mar 2021 is 13 whole months; the 14th completes on 15 Mar 2021)
#guard SeGlobal.CxxConcepts.monthsBetween "2020-01-15" "2021-03-14" == 13
#guard SeGlobal.CxxConcepts.monthsBetween "2020-01-15" "2021-03-15" == 14
-- provenance: property (independent expected value: calendar, ten years are 120 months)
#guard SeGlobal.CxxConcepts.monthsBetween "2016-07-01" "2026-07-01" == 120
-- provenance: property (independent expected value: calendar, an end date before the start has no whole month (documented as 0))
#guard SeGlobal.CxxConcepts.monthsBetween "2025-06-30" "2025-06-01" == 0
-- provenance: property (independent expected value: schema, dates are YYYY-MM-DD; another form is unreadable (documented as 0))
#guard SeGlobal.CxxConcepts.monthsBetween "2025-6-1" "2026-01-01" == 0
#guard SeGlobal.CxxConcepts.monthsBetween "2025-01-01" "2026-6-1" == 0
-- B1 helper tests: end
