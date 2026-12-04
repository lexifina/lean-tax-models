import UsGlobal.Pit

/-!
# United States: 2026 recurrent property tax on a household's real estate, parameter engine (nix plan, 30 Nov 2026)

`engineCharges table g` prices each real-estate record from one `PropertyParams` record per state (schema
`uscov/nonincome/property/SCHEMA.md`; records generated into `UsGlobal/PropertyParams26.lean`; a state is in
the table only when its worked cases match on a kept build).

**The real-estate record** is an `assets` entry of kind `home`, `realEstate` or `land` whose `region` is the two-letter
state code (a record without one stays with the model's Los Angeles default, UsGlobal/Transfers.lean), with:
`value` (market value), optional `assessed` (the assessor's assessed value; replaces value x ratio), `homestead`
(owner-occupied principal residence; default true only for the household's main home: the first record of kind `home`
in the household's `usState`; every other record false), `ownerAge` (default: the first adult's
age), `disabled` (default false), `localRatePct` (the combined local levy rate in percent of taxable value for the
parcel's county, city, school district and special districts; the county rate input), `county` (free text, for the
record only). Records carrying `propertyState` or a key starting `us` + the state code are left to existing keyed rules.

1. assessed value = `assessed`, else market value x the class assessment ratio (residential: kinds home and
   realEstate; land: kind land);
2. exemptions off assessed value: homestead (amount, and/or a percentage of assessed value, at least `hsMin`, at most `hsMax`), senior
   (homestead owners aged `senAge` or more), disabled (homestead owners with `disabled`); taxable = assessed - exemptions;
3. state levy (4100, state level): taxable x the state rate;
4. local levies (4100, local level): taxable x `localRatePct` when the record gives it; else the state's published
   average effective rate x market value (`defaultEffE8`; none = no local charge and a note). Whole dollars, half up.
-/

namespace UsGlobal.PropertyEngine26
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

structure PropertyParams where
  state : String
  stateName : String
  /-- assessment ratio, basis points of market value (10000 = 100 %) -/
  ratioRes : Int := 10000
  ratioLand : Int := 10000
  ratioCite : String := ""
  hsAmount : Int := 0
  /-- homestead exemption as a share of assessed value, basis points -/
  hsPctBp : Int := 0
  /-- most the homestead exemption can be (0 = no cap) -/
  hsMax : Int := 0
  /-- least the homestead exemption is (0 = no floor), before the cap and the assessed value -/
  hsMin : Int := 0
  hsCite : String := ""
  senAge : Int := 0
  senAmount : Int := 0
  senCite : String := ""
  disAmount : Int := 0
  disCite : String := ""
  /-- state levy, fraction of taxable value x 10^8 -/
  stateE8 : Int := 0
  stateCite : String := ""
  /-- published state average effective rate, fraction of market value x 10^8 (the default local levy) -/
  defaultEffE8 : Int := 0
  defaultCite : String := ""
  deferKeys : List String := []
  cites : String := ""
  notModelled : List String := []
  deriving Inhabited

def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def keysOf (j : Json) : List String :=
  match j with
  | .obj kvs => kvs.toList.map (·.1)
  | _ => []

def isStateCode (s : String) : Bool := s.length == 2 && s.all Char.isUpper

def isRealty (k : String) : Bool := k == "home" || k == "realEstate" || k == "land"

/-- A percent given as a JSON number, as a fraction x 10^8, half up. -/
def pctE8? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    some ((2 * n.mantissa * 1000000 + d) / (2 * d))
  | _ => none

def lookup (table : List (String × PropertyParams)) (st : String) : Option PropertyParams :=
  (table.find? (fun e => e.1 == st)).map (·.2)

def deferred (p : PropertyParams) (h j : Json) : Bool :=
  let pre := "us" ++ (p.state.take 1).toString ++ ((p.state.drop 1).toString.toLower)
  hasKey j "propertyState" || (keysOf j).any (fun k => k.startsWith pre)
    || p.deferKeys.any (fun k => hasKey j k || hasKey h k)

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

structure Prop26 where
  assessed : Int
  exempt : Int
  taxable : Int
  deriving Inhabited

/-- The household's main home: the first `assets` record of kind `home` in the household's state (`usState`; any state
when none is given). Only it is a homestead unless a record says `homestead` itself. -/
def mainHome (g : CanonGlobal) : Option Nat :=
  let hst := strField g.household.raw "usState"
  ((arr (g.raw.getObjValD "assets")).zipIdx.find? (fun (j, _) =>
    strField j "kind" == "home" && (hst == "" || strField j "region" == hst))).map (·.2)

def compute (p : PropertyParams) (g : CanonGlobal) (j : Json) (isMain : Bool := true) : Prop26 :=
  let k := strField j "kind"
  let v := pos (intField j "value")
  let assessed := if hasKey j "assessed" then pos (intField j "assessed")
    else divR .halfUp (v * (if k == "land" then p.ratioLand else p.ratioRes)) 10000
  let hs := boolField j "homestead" (k == "home" && isMain)
  let age : Int := if hasKey j "ownerAge" then intField j "ownerAge"
    else ((g.household.adults.head?.map (fun a => (a.age : Int))).getD 40)
  let hsEx0 := p.hsAmount + divR .halfUp (assessed * p.hsPctBp) 10000
  let hsEx0 := if p.hsMin > 0 then max hsEx0 p.hsMin else hsEx0
  let hsEx := if p.hsMax > 0 then min hsEx0 p.hsMax else hsEx0
  let ex := if !hs then 0 else
    hsEx + (if p.senAge > 0 && age >= p.senAge then p.senAmount else 0)
      + (if boolField j "disabled" then p.disAmount else 0)
  let ex := min ex assessed
  { assessed, exempt := ex, taxable := pos (assessed - ex) }

def stmt (p : PropertyParams) (cite detail : String) : String :=
  s!"{cite}; tax year 2026; parameter engine PropertyEngine26: {p.state} {detail}"


/-- South Dakota 2026 agricultural productivity valuation and owner-occupied school general fund levy classification
(SDCL §§ 10-6-127, 10-6-131, 10-13-37, 10-13-39, 10-12-42; SD DOR Opt Outs for School Districts Only — For Taxes
Payable in Calendar Year 2026, March 2025).
- SDCL § 10-6-127: cropland earning capacity = 35% of annual gross return; noncropland = 100% of annual gross return
  based on cash rent; capitalized at 6.6% to determine agricultural income value (productivity valuation).
- SDCL § 10-6-131: agricultural classification eligibility (county acreage threshold 20-160 acres or >= $2,500 gross
  ag income in 3 of prior 5 years; input flag `agQualified`, default true when agricultural class/fields are stated).
- SDCL § 10-13-37: equalized taxable valuation = 85% of assessed valuation.
- SDCL § 10-13-39 & § 10-12-42 (taxes payable in calendar year 2026; SL 2025, ch 47, § 1): school district general
  fund maximum levies per $1,000 of taxable valuation are $1.125 (agricultural), $2.518 (owner-occupied single-family
  dwelling), and $5.211 (other non-agricultural property). Non-school county/city/district levies vary by taxing
  district and may be supplied via `otherLocalMills` (mills per $1,000) or combined `localRatePct`.
Guarded strictly to tax year 2026, household entity, usState = "SD", no `assets` array, and explicit SD property keys. -/
def sdPropertyClassCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .household then [] else
  let h := g.household.raw
  if strField h "usState" != "SD" then [] else
  let hasAssets := !(arr (g.raw.getObjValD "assets")).isEmpty || !(arr (h.getObjValD "assets")).isEmpty
  if hasAssets then [] else
  let o := match h.getObjVal? "sdProperty" with | .ok j@(.obj _) => j | _ => h
  if !(hasKey o "propertyValue" || hasKey o "agProductivityValue" || hasKey o "agAcres") then [] else
  let pClass := (strField o "propertyClass").toLower
  let agQual := boolField o "agQualified" true
  let isAg := agQual && (pClass == "agricultural" || pClass == "ag" || hasKey o "agProductivityValue" || pos (intField o "agAcres") > 0)
  let isOO := !isAg && boolField o "ownerOccupied"
  let assessed : Int :=
    if isAg then
      let prodExplicit := pos (intField o "agProductivityValue")
      let acres := pos (intField o "agAcres")
      let grossPerAcre := pos (intField o "agGrossReturnPerAcre")
      let isNonCrop := (strField o "agLandType").toLower == "noncropland"
      if prodExplicit > 0 then prodExplicit
      else if acres > 0 && grossPerAcre > 0 then
        divR .halfUp (acres * grossPerAcre * (if isNonCrop then 1000 else 350)) 66
      else pos (intField o "propertyValue")
    else pos (intField o "propertyValue")
  if assessed <= 0 then [] else
  let taxable := divR .halfUp (assessed * 85) 100
  let schoolE8 : Int := if isAg then 112500 else if isOO then 251800 else 521100
  let otherMillsE8 : Int :=
    match pctE8? o "otherLocalMills" with
    | some v => divR .halfUp (pos v) 10
    | none => 0
  let totalE8 : Int :=
    match pctE8? o "localRatePct" with
    | some lr => pos lr
    | none => schoolE8 + otherMillsE8
  let classLabel := if isAg then "agricultural" else if isOO then "owner-occupied" else "other residential"
  let cite :=
    if isAg then
      "SDCL §§ 10-6-127, 10-6-131, 10-13-37, 10-12-42 (SL 2025, ch 47, § 1; SD DOR Opt Outs Pay 2026); tax year 2026"
    else
      "SDCL §§ 10-13-37, 10-13-39, 10-12-42 (SL 2025, ch 47, § 1; SD DOR Opt Outs Pay 2026); tax year 2026"
  [charge .propertyRecurrent s!"South Dakota local property tax ({classLabel})" taxable id
    (fun x => divR .halfUp (x * totalE8) 100000000) (level := .local)
    (statute := s!"{cite}; assessed {assessed}, taxable (85%) {taxable}, levy rate {totalE8} x 1e-8")]

/-- Michigan 2026 State Education Tax, Principal Residence Exemption (PRE), Proposal A Taxable Value Cap,
and Small Business Personal Property Tax Exemption (MCL 211.9o) for household-level MI property inputs
(when no top-level `assets` array is supplied, leaving `PropertyParams26.pMI` / `assets[]` unchanged).
Sources (fetched 2026-12-04):
- Mich. Const. Art. IX, § 3 (Proposal A of 1994); MCL 211.27(1); MCL 211.27a; City of Warren 2026 Assessing Brochure
  (Rev. 2026/01/05): "SEV: 50% of true cash value"; "Capped Value (CV): (Prior TV - losses) x (1 + CPI*) + additions"
  capped at 5%; "The 2026 CPI has been calculated at 2.70%." (IRM = 1.027); transfer uncapping to SEV.
- State Education Tax (6 mills = 0.6% on all taxable real and non-exempt personal property) & PRE (exempts owner-occupied
  principal residence from up to 18.0 mills of local school operating tax, MCL 211.7cc / Revised School Code § 1211):
  MI Treasury Form 2368 (Rev. 04-19), SFA State Notes Spring 2016, SFA Major Michigan State Taxes (June 23, 2026),
  Canton Township 2026 Millage Rates.
- Small Business Personal Property Tax Exemption (MCL 211.9o): MI Treasury Form 5076 (2026): combined true cash value of
  industrial and commercial personal property < $180,000 in the local tax collecting unit is exempt; otherwise assessed at
  50% of true cash value (MI STC / City of Ann Arbor Personal Property FAQ). -/
def miPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .household then [] else
  let h := g.household.raw
  if strField h "usState" != "MI" then [] else
  let hasAssets := !(arr (g.raw.getObjValD "assets")).isEmpty || !(arr (h.getObjValD "assets")).isEmpty
  if hasAssets then [] else
  let o := match h.getObjVal? "miProperty" with | .ok j@(.obj _) => j | _ => h
  let hasReal := hasKey o "homeValue" || hasKey o "assessedValue" || hasKey o "priorTaxableValue"
  let hasPpt := hasKey o "personalPropertyValue"
  if !hasReal && !hasPpt then [] else
  let realCharges : List Charge :=
    if !hasReal then [] else
    let sev : Int :=
      if hasKey o "assessedValue" then pos (intField o "assessedValue")
      else divR .halfUp (pos (intField o "homeValue") * 50) 100
    let priorTV := pos (intField o "priorTaxableValue")
    let transferred := boolField o "transferred"
    let taxable : Int :=
      if priorTV > 0 && !transferred then
        let losses := pos (intField o "losses")
        let additions := pos (intField o "additions")
        -- Proposal A cap: lesser of CPI inflation rate or 5.0%; 2026 CPI = 2.70% (IRM = 1.027)
        let cpiE8 : Int :=
          match pctE8? o "inflationRatePct" with
          | some v => min 5000000 (max 0 v)
          | none => 2700000
        let irmE8 : Int := 100000000 + cpiE8
        let capped := divR .halfUp (pos (priorTV - losses) * irmE8) 100000000 + additions
        if sev > 0 then min sev capped else capped
      else sev
    if taxable <= 0 then [] else
    let setCite :=
      "Mich. Const. Art. IX, § 3 (Proposal A of 1994); MCL 211.27(1); MCL 211.27a; State Education Tax (6 mills); City of Warren 2026 Assessing Brochure (2026 CPI 2.70%); tax year 2026"
    let setCharge :=
      [charge .propertyRecurrent "Michigan State Education property tax" taxable id
        (fun x => divR .halfUp (x * 600000) 100000000) (level := .state)
        (statute := s!"{setCite}; SEV {sev}, taxable {taxable}, 6 mills (0.6%)")]
    let schoolE8 : Int :=
      match pctE8? o "schoolOperatingMills" with
      | some v => divR .halfUp (pos v) 10
      | none => 1800000
    let schoolDueE8 : Int :=
      if hasKey o "principalResidence" then
        let isPRE := boolField o "principalResidence"
        let prePct : Int :=
          if !isPRE then 0
          else if hasKey o "prePct" then min 100 (pos (intField o "prePct"))
          else 100
        divR .halfUp (schoolE8 * (100 - prePct)) 100
      else 0
    let otherE8 : Int :=
      match pctE8? o "otherLocalMills" with
      | some v => divR .halfUp (pos v) 10
      | none => 0
    let localE8 : Int :=
      match pctE8? o "localRatePct" with
      | some lr => pos lr
      | none => schoolDueE8 + otherE8
    let localCharge :=
      if localE8 <= 0 then [] else
      let preCite :=
        "MCL 211.7cc (PA 206 of 1893); Revised School Code § 1211 (18-mill non-PRE local school operating levy); MI Treasury Form 2368; tax year 2026"
      [charge .propertyRecurrent "Michigan local property tax (PRE/school operating)" taxable id
        (fun x => divR .halfUp (x * localE8) 100000000) (level := .local)
        (statute := s!"{preCite}; taxable {taxable}, local rate {localE8} x 1e-8")]
    setCharge ++ localCharge
  let pptCharges : List Charge :=
    if !hasPpt then [] else
    let pptTcv := pos (intField o "personalPropertyValue")
    if pptTcv <= 0 then [] else
    let pptEligible := boolField o "pptEligible" true
    let pptClaimed := boolField o "pptExemptionClaimed" true
    let pptCite :=
      "MCL 211.9o (PA 206 of 1893); MI Treasury Form 5076 (2026 Small Business Property Tax Exemption, < $180,000 TCV); tax year 2026"
    if pptEligible && pptClaimed && pptTcv < 180000 then
      [charge .propertyRecurrent "Michigan personal property tax (MCL 211.9o small business exempt)" 0 id
        (fun _ => 0) (level := .state)
        (statute := s!"{pptCite}; TCV {pptTcv} < 180000 exempt")]
    else
      let pptTV : Int :=
        if hasKey o "personalPropertyTaxableValue" then pos (intField o "personalPropertyTaxableValue")
        else divR .halfUp (pptTcv * 50) 100
      let pptSet :=
        [charge .propertyRecurrent "Michigan State Education personal property tax" pptTV id
          (fun x => divR .halfUp (x * 600000) 100000000) (level := .state)
          (statute := s!"{pptCite}; TCV {pptTcv} >= 180000, taxable (50%) {pptTV}, 6-mill SET")]
      let pptLocalE8 : Int :=
        match pctE8? o "pptLocalMills" with
        | some v => divR .halfUp (pos v) 10
        | none => 0
      let pptLocal :=
        if pptLocalE8 <= 0 then [] else
        [charge .propertyRecurrent "Michigan local personal property tax" pptTV id
          (fun x => divR .halfUp (x * pptLocalE8) 100000000) (level := .local)
          (statute := s!"{pptCite}; taxable {pptTV}, local PPT rate {pptLocalE8} x 1e-8")]
      pptSet ++ pptLocal
  realCharges ++ pptCharges

def engineCharges (table : List (String × PropertyParams)) (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let assetCharges := (arr (g.raw.getObjValD "assets")).zipIdx.flatMap fun (j, i) =>
    -- model review, 2 Dec 2026 (CALC-US-1): a record without a region lies in the state the household states (not California:
    -- that stays with the Los Angeles default of UsGlobal/Transfers.lean)
    let r0 := strField j "region"
    let hst0 := strField g.household.raw "usState"
    let r := if r0 == "" && isStateCode hst0 && hst0 != "CA" then hst0 else r0
    if !isRealty (strField j "kind") || !isStateCode r then [] else
    match lookup table r with
    | none => []
    | some p =>
      if deferred p h j then [] else
      let c := compute p g j (mainHome g == some i)
      let v := pos (intField j "value")
      let detail := s!"value {v}, assessed {c.assessed}, exemptions {c.exempt}, taxable {c.taxable}"
      (if p.stateE8 <= 0 then [] else
        [charge .propertyRecurrent s!"{p.stateName} state property tax levy" c.taxable id
          (fun x => divR .halfUp (x * p.stateE8) 100000000) (event := s!"asset {i+1}") (level := .state)
          (statute := stmt p p.stateCite s!"{detail}, state rate {p.stateE8} x 1e-8")]) ++
      (match pctE8? j "localRatePct" with
       | some lr =>
         [charge .propertyRecurrent s!"{p.stateName} local property tax levies" c.taxable id
           (fun x => divR .halfUp (x * pos lr) 100000000) (event := s!"asset {i+1}") (level := .local)
           (statute := stmt p (p.ratioCite ++ "; " ++ p.hsCite) s!"{detail}, local rate {lr} x 1e-8 given for the parcel")]
       | none =>
         if p.defaultEffE8 <= 0 then [] else
         [charge .propertyRecurrent s!"{p.stateName} local property tax levies (state average effective rate)" v id
           (fun x => divR .halfUp (x * p.defaultEffE8) 100000000) (event := s!"asset {i+1}") (level := .local)
           (statute := stmt p p.defaultCite s!"no local rate given: the published state average effective rate {p.defaultEffE8} x 1e-8 of market value {v}")])
  assetCharges ++ sdPropertyClassCharges g ++ miPropertyCharges g

def engineNotes (table : List (String × PropertyParams)) (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let ps := (arr (g.raw.getObjValD "assets")).filterMap fun j =>
    -- model review, 2 Dec 2026 (CALC-US-1): a record without a region lies in the state the household states (not California:
    -- that stays with the Los Angeles default of UsGlobal/Transfers.lean)
    let r0 := strField j "region"
    let hst0 := strField g.household.raw "usState"
    let r := if r0 == "" && isStateCode hst0 && hst0 != "CA" then hst0 else r0
    if !isRealty (strField j "kind") || !isStateCode r then none else
    match lookup table r with
    | some p => if deferred p h j then none else some (p, hasKey j "localRatePct")
    | none => none
  let uniq := ps.foldl (fun acc q => if acc.any (·.1.state == q.1.state) then acc else acc ++ [q]) []
  uniq.map fun (p, given) =>
    s!"4100 incomplete: {p.stateName} 2026 property tax by the parameter engine (UsGlobal/PropertyEngine26.lean): " ++
      (if given then "local levies at the localRatePct given for the parcel; "
       else if p.defaultEffE8 > 0 then "no localRatePct given: local levies at the published state average effective rate on market value (the county, city and school rates of the parcel decide the real figure); "
       else "no localRatePct given and no published state average rate: local levies not charged (this is not a zero liability); ") ++
      "assessment caps, freezes, circuit breakers and levy limits are not modelled unless the parcel's assessed value is given" ++
      (if p.notModelled.isEmpty then "" else "; not modelled: " ++ "; ".intercalate p.notModelled)

end UsGlobal.PropertyEngine26
