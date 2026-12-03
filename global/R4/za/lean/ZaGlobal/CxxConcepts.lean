import TaxKernel.Global2

/-!
# ZA: cross-border and time concepts (CXX; optional inputs, absent by default)

Concept keys of the input registry (`"by": "CXX"`, `"concept": true`), read on each adult of a household line:
`yearsResident` (tax years since the adult became resident, 0 = the year of arrival), `yearsNonResidentBefore`
(consecutive tax years of non-residence before that), `inboundRegimeElected` (the adult applied for a regime that
needs an application or a ruling), `daysOutsideCountry` and `wagesForWorkAbroad` (remuneration for employment
exercised abroad, not in `wages`), `taxResident` (false: taxed as a non-resident on the employment income) and
`departureDate` (the day the adult ceases to be resident; holdings in `assets[]` with `cost` and `stakeBp`). Each
rule below is the statute's; a line without these keys books nothing here, so
every output is byte-identical (cover/CXX/compat/za.txt). The income tax effect is the 1.x income tax with the
adjusted wages less the 1.x income tax without (stacked), plus a flat-rate tax where the statute replaces the scale.

**South Africa.** Income Tax Act s. 9H (2): a person who ceases to be resident is treated as having disposed of each
asset (other than immovable property in the Republic) at market value on the day before; 40 % of the net gain is
included in taxable income (Eighth Schedule para. 10).
-/

namespace ZaGlobal.CxxConcepts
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
def adultsJ (g : CanonGlobal) : List Json := (arrField g.household.raw "adults").toList
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000

def withWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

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
  cap : Int := -1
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
  /-- acquired before this date (YYYY-MM-DD) -/
  before : String
  /-- and on or after this date ("" = no lower bound) -/
  onOrAfter : String := ""
  /-- only holdings below this stake (bp; −1 = any) -/
  stakeBelowBp : Int := -1
  kind : AcqKind := .exempt
  deriving Inhabited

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
  (optBool a ["national"]).getD false || (optStr a ["nationality"]).getD "" == cc

def inboundFor (cc : String) (rs : Rules) (year : Int) (a : Json) (w : Int) : Option Inbound :=
  match optInt a ["yearsResident"] with
  | none => none
  | some y =>
    let absent := (optInt a ["yearsNonResidentBefore"]).getD 1000
    let elected := (optBool a ["inboundRegimeElected"]).getD false
    rs.inbound.find? fun r =>
      decide (r.firstYear ≤ y) && decide (y < r.years) && decide (absent ≥ r.minAbsent)
      && decide (r.arrivalFrom ≤ year - y) && decide (year - y ≤ r.arrivalTo) && decide (w ≥ r.minWages)
      && (!r.election || elected || (decide (r.autoAbove ≥ 0) && decide (w > r.autoAbove)))
      && (!r.foreignersOnly || !isNational cc a)

def inboundCharges (cc : String) (rs : Rules) (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let c := g.household
  let child := c.children.any (fun k => decide (k.age < 18))
  let year : Int := (optInt g.raw ["year"]).getD ((optInt c.raw ["year"]).getD 2025)
  (adultsJ g).zipIdx.filterMap fun (a, i) =>
    let w := ((c.adults[i]?).map (·.wages)).getD 0
    match inboundFor cc rs year a w with
    | none => none
    | some r =>
      let part := max 0 (min (max 0 w) (r.part (max 0 w) child))
      let base := jsonIncomeTax (pit args c)
      let d := jsonIncomeTax (pit args (withWages c i (-part))) - base + (if r.kind == .flat then mulBp part r.flatBp else 0)
      let note := if (optInt a ["yearsNonResidentBefore"]).isNone then "; yearsNonResidentBefore not given: taken as met" else ""
      some (flatCharge .pit s!"{r.name} (adult {i + 1})" d (base := part) (statute := r.statute ++ note))

def foreignWorkCharges (rs : Rules) (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.foreignWork with
  | none => []
  | some f =>
    let c := g.household
    let adds := (adultsJ g).zipIdx.filterMap fun (a, i) =>
      match optInt a ["wagesForWorkAbroad"] with
      | none => none
      | some fw =>
        let days := (optInt a ["daysOutsideCountry"]).getD 0
        let ex0 := if days ≥ f.minDays then mulBp (max 0 fw) f.exemptBp else 0
        let ex := if f.cap < 0 then ex0 else min ex0 f.cap
        some (i, max 0 fw - ex)
    if adds.isEmpty then [] else
    let c' := adds.foldl (fun acc (i, d) => withWages acc i d) c
    [flatCharge .pit s!"{f.name}: remuneration for work abroad (taxable part)"
      (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args c)) (base := adds.foldl (fun s (_, d) => s + d) 0) (statute := f.statute)]

def nonResidentCharges (rs : Rules) (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.nonResident with
  | none => []
  | some n =>
    let c := g.household
    (adultsJ g).zipIdx.filterMap fun (a, i) =>
      if (optBool a ["taxResident"]) != some false then none else
      let w := max 0 (((c.adults[i]?).map (·.wages)).getD 0)
      let scale := jsonIncomeTax (pit args c) - jsonIncomeTax (pit args (withWages c i (-w)))
      let alt := decide (n.altBp ≥ 0) && n.altStates.contains ((optStr a ["residenceCountry"]).getD "")
      let t := match n.kind with
        | .flat bp => mulBp (max 0 (w - n.deduction)) (if alt then n.altBp else bp)
        | .atLeast bp => max scale (mulBp w bp)
        | .bands bs => bandsTax bs w
      some (flatCharge .pit s!"{n.name} (adult {i + 1})" (t - scale) (base := w) (statute := n.statute))

def exitCharges (rs : Rules) (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.exit with
  | none => []
  | some e =>
    let c := g.household
    let year : Int := (optInt g.raw ["year"]).getD ((optInt c.raw ["year"]).getD 2025)
    let ra := (arrField g.raw "assets").toList
    (adultsJ g).zipIdx.filterMap fun (a, i) =>
      match optStr a ["departureDate"] with
      | none => none
      | some d =>
        if ((d.take 4).toString.toInt?) != some year then none else
        let yrs := (optInt a ["yearsResident"]).getD 1000
        let hs := (g.assets.zipIdx.filter fun (x, k) => x.person == i && e.kinds.contains x.kind
            && (decide (e.minStakeBp < 0) || decide ((optInt (ra.getD k Json.null) ["stakeBp"]).getD 0 ≥ e.minStakeBp))).map
          fun (x, k) => (x.value, (optInt (ra.getD k Json.null) ["cost"]).getD x.value, (optInt (ra.getD k Json.null) ["stakeBp"]).getD 0)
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
  let ra := (arrField g.raw "disposals").toList
  if !(ra.any fun r => (optStr r ["acquisitionDate"]).isSome) then g else
  let year : Int := (optInt g.raw ["year"]).getD ((optInt g.household.raw ["year"]).getD 2025)
  let lineDate := (optStr g.raw ["date"]).getD s!"{year}-07-01"
  let one (d : Disposal) (r : Json) : Disposal × Json :=
    match optStr r ["acquisitionDate"] with
    | none => (d, r)
    | some a =>
      let sold := (optStr r ["date"]).getD lineDate
      let hm := if (optInt r ["heldMonths"]).isSome then d.heldMonths else monthsBetween a sold
      let ay := if (optInt r ["acquiredYear"]).isSome then d.acquiredYear else ((((a.take 4).toString.toNat?)).getD 0)
      let d1 := { d with heldMonths := hm, acquiredYear := ay }
      let r1 := match r with
        | .obj _ => (r.setObjVal! "heldMonths" (toJson hm)).setObjVal! "acquiredYear" (toJson ay)
        | _ => r
      let stake := (optInt r ["stakeBp"]).getD d.stakeBp
      match rs.acq.find? (fun x => x.kinds.contains d.kind && decide (a < x.before) && (x.onOrAfter == "" || decide (a ≥ x.onOrAfter))
          && (decide (x.stakeBelowBp < 0) || decide (stake < x.stakeBelowBp))) with
      | none => (d1, r1)
      | some x =>
        match x.kind with
        | .exempt => ({ d1 with proceeds := d1.cost + d1.costs }, r1)
        | .gainShareOfProceeds bp => ({ d1 with cost := d1.proceeds - mulBp d1.proceeds bp - d1.costs }, r1)
  let pairs := (g.disposals.zipIdx.map fun (d, i) => one d (ra.getD i Json.null))
  let raw' := match g.raw with
    | .obj _ => g.raw.setObjVal! "disposals" (Json.arr (pairs.map (·.2)).toArray)
    | _ => g.raw
  { g with disposals := pairs.map (·.1), raw := raw' }

/-- concept `purchaserStatus` on a purchase: the buyer is a non-resident or foreign buyer for the statute's purchase
rules when the status is one the country lists (`purchaserForeign`); a line without the key is returned unchanged -/
def buyerAdjust (rs : Rules) (g : CanonGlobal) : CanonGlobal :=
  let ra := (arrField g.raw "purchases").toList
  if rs.purchaserForeign.isEmpty || !(ra.any fun r => (optStr r ["purchaserStatus"]).isSome) then g else
  let one (p : Purchase) (r : Json) : Purchase × Json :=
    match optStr r ["purchaserStatus"] with
    | none => (p, r)
    | some s =>
      let nr := rs.purchaserForeign.contains s
      ({ p with nonResident := nr }, match r with | .obj _ => r.setObjVal! "nonResident" (toJson nr) | _ => r)
  let pairs := g.purchases.zipIdx.map fun (p, i) => one p (ra.getD i Json.null)
  let raw' := match g.raw with
    | .obj _ => g.raw.setObjVal! "purchases" (Json.arr (pairs.map (·.2)).toArray)
    | _ => g.raw
  { g with purchases := pairs.map (·.1), raw := raw' }

/-- the statutes of the acquisition-date rules that touched a line, listed as a note -/
def acqNotes (rs : Rules) (g : CanonGlobal) : List String :=
  let ra := (arrField g.raw "disposals").toList
  if !(ra.any fun r => (optStr r ["acquisitionDate"]).isSome) || rs.acq.isEmpty then [] else
  ["disposals: acquisitionDate read (holding period from it; " ++ String.intercalate "; " (rs.acq.map (·.statute)) ++ ")"]

def ex (_yr : String) : Exit :=
  { name := "Exit charge (ITA s. 9H)", statute := "Income Tax Act s. 9H (2) (deemed disposal at market value on ceasing to be resident); Eighth Schedule para. 10 (40 % inclusion)",
    kinds := [.listedShares, .unlistedShares, .bonds, .business], kind := .ordinary 4000 }
def rules (_yr : String) : Rules :=
  { exit := some (ex _yr) }

def family (yr : String) (pit : List String → Canon → Json) : Family :=
  { name := "cross-border and time concepts (CXX)", covers := [],
    run := fun args g _ => if g.companyOnly then [] else
      let cs := inboundCharges "ZA" (rules yr) pit args g ++ foreignWorkCharges (rules yr) pit args g
        ++ nonResidentCharges (rules yr) pit args g ++ exitCharges (rules yr) pit args g
      -- a year whose income tax is not modelled (the PIT line is null) books nothing here either
      if cs.isEmpty then [] else
      match pit args g.household with
      | .null => []
      | _ => cs }

/-- years from `a` to `b`, a part of a year counted as a year (Eighth Schedule para 30 (1): N and T) -/
def zaYearsUp (a b : String) : Int :=
  let m := monthsBetween a b
  let sameDay := ((a.drop 8).take 2).toString == ((b.drop 8).take 2).toString
  (m / 12 : Nat) + (if m % 12 != 0 || !sameDay then 1 else 0)

/-- Income Tax Act 58 of 1962, Eighth Schedule paras 25-30: an asset acquired before the valuation date
(1 October 2001) has base cost = valuation date value + expenditure from that date (para 25). Where the proceeds
exceed the expenditure, para 26 (1) lets the person adopt (a) the market value on the valuation date, (b) 20 % of
the proceeds less the later expenditure, or (c) the time-apportionment base cost of para 30:
Y = B + [(P - B) x N / (T + N)], N and T the years before and from the valuation date, a part of a year counted
as a year, and P = R x B / (A + B) where expenditure A was incurred from that date. SARS, 'Assets acquired
before 1 October 2001': « Market value on 1 October 2001; Time-apportionment base cost (TAB); 20% x (Proceeds -
post-valuation date expenditure) ». The highest of the values the line allows is taken (the person's choice);
the market value only where the line states it (`marketValue2001`) and it leaves no loss. Disposals whose
proceeds do not exceed the expenditure (paras 26 (2)-(3), 27) are left as stated. The line's own words for the
asset (`asset`, `primaryResidence`) and the sale day (`disposalDate`) are read where `kind` and `date` are absent. -/
def vdvAdjust (g : CanonGlobal) : CanonGlobal :=
  let ra := (arrField g.raw "disposals").toList
  if !(ra.any fun r => (optStr r ["acquisitionDate"]).isSome || (optStr r ["asset"]).isSome) then g else
  let year : Int := (optInt g.raw ["year"]).getD ((optInt g.household.raw ["year"]).getD 2025)
  let lineDate := (optStr g.raw ["date"]).getD s!"{year}-07-01"
  let one (d : Disposal) (r : Json) : Disposal × Json :=
    -- the asset named in the line's own word
    let (d, r) := match optStr r ["kind"], optStr r ["asset"] with
      | none, some a =>
        let k := if a == "primaryResidence" then "home" else a
        let home := d.mainHome || a == "primaryResidence"
        ({ d with kind := AssetKind.ofString k, mainHome := home },
          match r with
          | .obj _ => (r.setObjVal! "kind" (Json.str k)).setObjVal! "mainHome" (Json.bool home)
          | _ => r)
      | _, _ => (d, r)
    let r := match optStr r ["date"], optStr r ["disposalDate"], r with
      | none, some s, .obj _ => r.setObjVal! "date" (Json.str s)
      | _, _, _ => r
    let sold := (optStr r ["date"]).getD lineDate
    match optStr r ["acquisitionDate"] with
    | none => (d, r)
    | some a =>
      let vd := "2001-10-01"
      let mv0 := (optInt r ["marketValue2001"]).getD 0
      -- Eighth Schedule para 27 (3) (a) (2026 key on): proceeds not above expenditure, pre-valuation-date expenditure at
      -- least the proceeds and above the market value on valuation date: the valuation date value is the higher of that
      -- market value and the proceeds less the expenditure incurred on or after the valuation date.
      if year ≥ 2026 && a.length ≥ 10 && decide (a < vd) && !(decide (sold < vd)) && !(decide (d.cost + d.costs < d.proceeds)) &&
          mv0 > 0 && d.cost ≥ d.proceeds && d.cost > mv0 then
        let vdv := max mv0 (d.proceeds - d.costs)
        ({ d with cost := vdv }, match r with | .obj _ => r.setObjVal! "cost" (toJson vdv) | _ => r)
      else
      if a.length < 10 || !(decide (a < vd)) || decide (sold < vd) || !(decide (d.cost + d.costs < d.proceeds)) || decide (d.cost < 0) then (d, r) else
      let n := zaYearsUp a vd
      let t := zaYearsUp vd sold
      let p := if d.costs == 0 then d.proceeds else divR .halfUp (d.proceeds * d.cost) (d.cost + d.costs)
      let tab := d.cost + divR .halfUp ((p - d.cost) * n) (t + n)
      let p20 := divR .halfUp ((d.proceeds - d.costs) * 20) 100
      let mv := (optInt r ["marketValue2001"]).getD 0
      let mvOk := if decide (mv ≤ d.proceeds - d.costs) then mv else 0
      -- para 26 (3) (2026 key on): market value adopted and the proceeds do not exceed it: the valuation date value is the
      -- proceeds less the expenditure incurred on or after the valuation date (no gain).
      let vdv := if year ≥ 2026 && mv > 0 && mv ≥ d.proceeds - d.costs then d.proceeds - d.costs else max tab (max p20 mvOk)
      ({ d with cost := vdv }, match r with | .obj _ => r.setObjVal! "cost" (toJson vdv) | _ => r)
  let pairs := (g.disposals.zipIdx.map fun (d, i) => one d (ra.getD i Json.null))
  let raw' := match g.raw with
    | .obj _ => g.raw.setObjVal! "disposals" (Json.arr (pairs.map (·.2)).toArray)
    | _ => g.raw
  { g with disposals := pairs.map (·.1), raw := raw' }

-- para 30: acquired 1 March 1985, sold 1 September 2025: N = 17, T = 24
#guard zaYearsUp "1985-03-01" "2001-10-01" == 17 ∧ zaYearsUp "2001-10-01" "2025-09-01" == 24 ∧ zaYearsUp "2001-10-01" "2025-10-01" == 24

/-- Eighth Schedule para 45 (2): where more than one person has an interest in a primary residence, the amount
disregarded under para 45 (1) is apportioned in relation to each interest. Two or more `mainHome` disposals by
different persons of one household in one line are read as their interests in the same primary residence (spouses'
shares): each gets the part of the amount (the year's `mainHomeCap` of the capital gains rule) that its proceeds bear to the proceeds of all of them, taken here as base
cost, and the kernel's per-disposal exclusion is switched off for them. -/
def prApportion (cap : Int) (g : CanonGlobal) : CanonGlobal :=
  let homes := g.disposals.filter (·.mainHome)
  let tot := (homes.map fun d => pos d.proceeds).foldl (· + ·) 0
  if ((homes.map (·.person)).eraseDups).length < 2 || tot == 0 then g else
  let ra := (arrField g.raw "disposals").toList
  let pairs := g.disposals.zipIdx.map fun (d, i) =>
    let r := ra.getD i Json.null
    if !d.mainHome then (d, r) else
    let share := divR .halfUp (cap * pos d.proceeds) tot
    let c := d.cost + min (pos d.gain) share
    ({ d with cost := c, mainHome := false },
      match r with
      | .obj _ => (r.setObjVal! "cost" (toJson c)).setObjVal! "mainHome" (Json.bool false)
      | _ => r)
  let raw' := match g.raw with
    | .obj _ => g.raw.setObjVal! "disposals" (Json.arr (pairs.map (·.2)).toArray)
    | _ => g.raw
  { g with disposals := pairs.map (·.1), raw := raw' }

def wrapModel (m : GlobalModel) : GlobalModel :=
  let rs := rules m.year
  { m with families := (m.families.map fun f => { f with run := fun a g p => f.run a (buyerAdjust rs (acqAdjust rs (prApportion (if m.year == "2026" then 3000000 else 2000000) (vdvAdjust g)))) p }) ++ [family m.year m.pit] }
def wrap (d : DatedModel) : DatedModel := { d with base := wrapModel d.base, years := d.years.map wrapModel }

end ZaGlobal.CxxConcepts
