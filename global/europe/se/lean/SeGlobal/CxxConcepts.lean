import TaxKernel.Global2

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
def adultsJ (g : CanonGlobal) : List Json := (arrField g.household.raw "adults").toList
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000

def withWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- Set the internal employee-pension wage base without changing taxable employment wages. -/
def withEmployeePensionWages (c : Canon) (i : Nat) (w : Int) : Canon :=
  { c with raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults"
                    (Json.arr (as.modify i fun a => a.setObjVal! "__seEmployeePensionWages" (toJson w))) else c.raw }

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

/-- Employee coverage is separate from employer contribution relief. The explicit employee fact wins;
a full employer-eligibility declaration or a declared short posting supplies coverage otherwise. -/
def foreignEmployeeCovered (a : Json) : Bool :=
  match optBool a ["seForeignEmployeePensionCovered"] with
  | some b => b
  | none => (optBool a ["seForeignWorkSscEligible"] == some true) ||
      (optBool a ["sePostingBySwedishEmployerExpectedMaxOneYear"] == some true)

def foreignWorkCharges (rs : Rules) (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.foreignWork with
  | none => []
  | some f =>
    let c := g.household
    let adds := (adultsJ g).zipIdx.filterMap fun (a, i) =>
      match optInt a ["wagesForWorkAbroad"] with
      | none => none
      | some fw => if fw == 0 then none else
        -- IL 3 kap. 9–12 §§: a day count does not establish the complete statutory conditions.
        let eligible := optBool a ["seForeignWorkExemptionEligible"] == some true
        let ex0 := if eligible then mulBp (max 0 fw) f.exemptBp else 0
        let ex := if f.cap < 0 then ex0 else min ex0 f.cap
        let taxable := max 0 fw - ex
        let domestic := (((c.adults[i]?).map (·.wages)).getD 0)
        let oldFeeWages := min (max 0 domestic) (max 0 ((optInt a ["__seEmployeePensionWages"]).getD domestic))
        -- SFB 59 kap. 34 § and Lag (1994:1744) 3 §: covered employment may be income-tax exempt.
        let feeWages := oldFeeWages + (if foreignEmployeeCovered a then max 0 fw else 0)
        some (i, taxable, feeWages)
    if adds.isEmpty then [] else
    let c' := adds.foldl (fun acc (i, d, w) => withEmployeePensionWages (withWages acc i d) i w) c
    let before := pit args c
    let after := pit args c'
    let feeDelta := jInt after "employeeSocial" - jInt before "employeeSocial"
    [flatCharge .pit s!"{f.name}: remuneration for work abroad (taxable part)"
      (jsonIncomeTax after - jsonIncomeTax before) (base := adds.foldl (fun s (_, d, _) => s + d) 0) (statute := f.statute)] ++
    (if feeDelta == 0 then [] else [flatCharge .sscEmployee "Allmän pensionsavgift på täckt arbetsinkomst"
      feeDelta (level := .social) (bearer := .entity)
      (statute := "Lag (1994:1744) 2–4 §§; socialförsäkringsbalken 59 kap. 8 §; IL 67 kap. 4 §")])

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

def family (yr : String) (pit : List String → Canon → Json) : Family :=
  { name := "cross-border and time concepts (CXX)", covers := [],
    run := fun args g _ => if g.companyOnly then [] else
      let cs := inboundCharges "SE" (rules yr) pit args g ++ foreignWorkCharges (rules yr) pit args g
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
  let hasForeign := adults.any fun a => decide (((optInt a ["wagesForWorkAbroad"]).getD 0) > 0)
  let missing := adults.any fun a =>
    decide (((optInt a ["wagesForWorkAbroad"]).getD 0) > 0) &&
      (optBool a ["seForeignWorkExemptionEligible"]).isNone
  let coverageUnknown := adults.any fun a =>
    decide (((optInt a ["wagesForWorkAbroad"]).getD 0) > 0) &&
      (optBool a ["seForeignEmployeePensionCovered"]).isNone &&
      (optBool a ["seForeignWorkSscEligible"] != some true ||
       optBool a ["seForeignWorkExemptionEligible"] == some true)
  -- Lag (1994:1744) 3 §: the tax-liability condition's scope for exempt employment needs confirmation.
  let exemptFeeUnresolved := adults.any fun a =>
    decide (((optInt a ["wagesForWorkAbroad"]).getD 0) > 0) &&
      optBool a ["seForeignWorkExemptionEligible"] == some true &&
      optBool a ["seForeignEmployeePensionCovered"] != some false
  let otherUnresolved := adults.any fun a =>
    decide (((optInt a ["wagesForWorkAbroad"]).getD 0) > 0) &&
      (optBool a ["taxResident"] == some false || decide (((optInt a ["wages"]).getD 0) < 0))
  if !hasForeign then [] else
    ["Foreign work: partial foreign taxation, one-year and special ship rules, and changed circumstances are not modelled (IL 3 kap. 9–13 §§).",
     "gross/net: wagesForWorkAbroad is not automatically included in gross resources; totals are incomplete unless the income is separately represented (incomplete)."] ++
    (if missing then ["1100: foreign-work exemption eligibility is not stated; foreign remuneration is treated as taxable pending confirmation (incomplete)."] else []) ++
    (if coverageUnknown || exemptFeeUnresolved || otherUnresolved then [
      "2100: foreign employee pension coverage or the fee on tax-exempt employment is incomplete; the contribution is provisional (incomplete).",
      "1100: the related foreign employee pension-fee credit is incomplete; the tax total is provisional (incomplete)."] else [])

def wrapModel (m : GlobalModel) : GlobalModel :=
  let rs := rules m.year
  { m with families := (m.families.map fun f => { f with run := fun a g p => f.run a (buyerAdjust rs (acqAdjust rs g)) p }) ++ [family m.year m.pit],
           unsupported := fun a g => m.unsupported a g ++ foreignWorkNotes g }
def wrap (d : DatedModel) : DatedModel := { d with base := wrapModel d.base, years := d.years.map wrapModel }

end SeGlobal.CxxConcepts
