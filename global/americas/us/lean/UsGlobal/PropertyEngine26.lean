import UsGlobal.UsState
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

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
  /-- L057 D5: the jurisdiction (was its USPS code as a String) -/
  state : UsState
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
  let pre := "us" ++ (p.state.code.take 1).toString ++ ((p.state.code.drop 1).toString.toLower)
  TaxKernel.K.«propertyState».has j || (keysOf j).any (fun k => k.startsWith pre)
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
  let hst := TaxKernel.K.«usState».str g.household.raw
  ((arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.find? (fun (j, _) =>
    TaxKernel.K.«kind».str j == "home" && (hst == "" || TaxKernel.K.«region».str j == hst))).map (·.2)

def compute (p : PropertyParams) (g : CanonGlobal) (j : Json) (isMain : Bool := true) : Prop26 :=
  let k := TaxKernel.K.«kind».str j
  let v := pos (TaxKernel.K.«value».int j)
  let assessed := if TaxKernel.K.«assessed».has j then pos (TaxKernel.K.«assessed».int j)
    else divR .halfUp (v * (if k == "land" then p.ratioLand else p.ratioRes)) 10000
  let hs := TaxKernel.K.«homestead».bool j (k == "home" && isMain)
  let age : Int := if TaxKernel.K.«ownerAge».has j then TaxKernel.K.«ownerAge».int j
    else ((g.household.adults.head?.map (fun a => (a.age : Int))).getD 40)
  let hsEx0 := p.hsAmount + divR .halfUp (assessed * p.hsPctBp) 10000
  let hsEx0 := if p.hsMin > 0 then max hsEx0 p.hsMin else hsEx0
  let hsEx := if p.hsMax > 0 then min hsEx0 p.hsMax else hsEx0
  let ex := if !hs then 0 else
    hsEx + (if p.senAge > 0 && age >= p.senAge then p.senAmount else 0)
      + (if TaxKernel.K.«disabled».bool j then p.disAmount else 0)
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
  if TaxKernel.K.«usState».str h != "SD" then [] else
  let hasAssets := !(arr (g.raw.getObjValD TaxKernel.K.«assets».name)).isEmpty || !(arr (h.getObjValD TaxKernel.K.«assets».name)).isEmpty
  if hasAssets then [] else
  let o := match h.getObjVal? TaxKernel.K.«sdProperty».name with | .ok j@(.obj _) => j | _ => h
  if !(TaxKernel.K.«propertyValue».has o || TaxKernel.K.«agProductivityValue».has o || TaxKernel.K.«agAcres».has o) then [] else
  let pClass := (TaxKernel.K.«propertyClass».str o).toLower
  let agQual := TaxKernel.K.«agQualified».bool o true
  let isAg := agQual && (pClass == "agricultural" || pClass == "ag" || TaxKernel.K.«agProductivityValue».has o || pos (TaxKernel.K.«agAcres».int o) > 0)
  let isOO := !isAg && TaxKernel.K.«ownerOccupied».bool o
  let assessed : Int :=
    if isAg then
      let prodExplicit := pos (TaxKernel.K.«agProductivityValue».int o)
      let acres := pos (TaxKernel.K.«agAcres».int o)
      let grossPerAcre := pos (TaxKernel.K.«agGrossReturnPerAcre».int o)
      let isNonCrop := (TaxKernel.K.«agLandType».str o).toLower == "noncropland"
      if prodExplicit > 0 then prodExplicit
      else if acres > 0 && grossPerAcre > 0 then
        divR .halfUp (acres * grossPerAcre * (if isNonCrop then 1000 else 350)) 66
      else pos (TaxKernel.K.«propertyValue».int o)
    else pos (TaxKernel.K.«propertyValue».int o)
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
  if TaxKernel.K.«usState».str h != "MI" then [] else
  let hasAssets := !(arr (g.raw.getObjValD TaxKernel.K.«assets».name)).isEmpty || !(arr (h.getObjValD TaxKernel.K.«assets».name)).isEmpty
  if hasAssets then [] else
  let o := match h.getObjVal? TaxKernel.K.«miProperty».name with | .ok j@(.obj _) => j | _ => h
  let hasReal := TaxKernel.K.«homeValue».has o || TaxKernel.K.«assessedValue».has o || TaxKernel.K.«priorTaxableValue».has o
  let hasPpt := TaxKernel.K.«personalPropertyValue».has o
  if !hasReal && !hasPpt then [] else
  let realCharges : List Charge :=
    if !hasReal then [] else
    let sev : Int :=
      if TaxKernel.K.«assessedValue».has o then pos (TaxKernel.K.«assessedValue».int o)
      else divR .halfUp (pos (TaxKernel.K.«homeValue».int o) * 50) 100
    let priorTV := pos (TaxKernel.K.«priorTaxableValue».int o)
    let transferred := TaxKernel.K.«transferred».bool o
    let taxable : Int :=
      if priorTV > 0 && !transferred then
        let losses := pos (TaxKernel.K.«losses».int o)
        let additions := pos (TaxKernel.K.«additions».int o)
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
      if TaxKernel.K.«principalResidence».has o then
        let isPRE := TaxKernel.K.«principalResidence».bool o
        let prePct : Int :=
          if !isPRE then 0
          else if TaxKernel.K.«prePct».has o then min 100 (pos (TaxKernel.K.«prePct».int o))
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
    let pptTcv := pos (TaxKernel.K.«personalPropertyValue».int o)
    if pptTcv <= 0 then [] else
    let pptEligible := TaxKernel.K.«pptEligible».bool o true
    let pptClaimed := TaxKernel.K.«pptExemptionClaimed».bool o true
    let pptCite :=
      "MCL 211.9o (PA 206 of 1893); MI Treasury Form 5076 (2026 Small Business Property Tax Exemption, < $180,000 TCV); tax year 2026"
    if pptEligible && pptClaimed && pptTcv < 180000 then
      [charge .propertyRecurrent "Michigan personal property tax (MCL 211.9o small business exempt)" 0 id
        (fun _ => 0) (level := .state)
        (statute := s!"{pptCite}; TCV {pptTcv} < 180000 exempt")]
    else
      let pptTV : Int :=
        if TaxKernel.K.«personalPropertyTaxableValue».has o then pos (TaxKernel.K.«personalPropertyTaxableValue».int o)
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

/-- Nevada 2026 countywide average combined property tax rates ($ per $100 of assessed value, expressed in 1e-8
of assessed value, i.e., 2.9656% = 2965600), from Nevada Dept. of Taxation, "Property Tax Rates for Nevada Local
Governments FY 2026-2027" (Redbook, certified June 25, 2026, revised 9/8/2026, p. 4; NRS 361.0445).
Each combined rate includes the $0.17/$100 state levy ($0.15 + $0.02 under SB 502 (2025, 35th Spec. Sess.) outside
the $3.64 statutory cap of NRS 361.453, for a $3.66 maximum combined rate). -/
private def nvRedbookRateE8 (county : String) : Int :=
  match county.toLower with
  | "carson city" | "carson" => 3540000
  | "churchill"              => 3063500
  | "clark"                  => 2965600
  | "douglas"                => 3114300
  | "elko"                   => 3050200
  | "esmeralda"              => 3119100
  | "eureka"                 => 2078200
  | "humboldt"               => 2575400
  | "lander"                 => 3359300
  | "lincoln"                => 3072800
  | "lyon"                   => 3561100
  | "mineral"                => 3660000
  | "nye"                    => 3420100
  | "pershing"               => 3126300
  | "storey"                 => 3460700
  | "washoe"                 => 3523300
  | "white pine"             => 3658300
  | _                        => 3108600  -- FY 2026-27 statewide average combined nominal rate (Redbook p. 4)

/-- 200% double-declining balance depreciation with 5% residual floor for Nevada personal property
(NRS 361.227(4); NAC 361.1375; NV Dept. of Taxation Property Tax Elements and Applications p. 31, 39). -/
private def nvDdbDepreciate (cost lifeYears ageYears : Int) : Int :=
  if cost <= 0 then 0
  else if lifeYears <= 0 || ageYears <= 0 then cost
  else
    let floorVal := divR .halfUp (cost * 5) 100
    let steps := (min ageYears 50).toNat
    let rec loop (n : Nat) (v : Int) : Int :=
      match n with
      | 0 => v
      | k + 1 =>
        let dep := divR .halfUp (v * 2) lifeYears
        let next := max floorVal (v - dep)
        loop k next
    loop steps cost

/-- Nevada 2026 ad valorem property tax special rules for explicit `nvProperty` inputs (when no top-level `assets`
array is supplied, leaving `PropertyParams26.pNV` / `assets[]` unchanged). Supports both household and company
entities when `nvProperty` object is present in `household` or `company`.
Official sources (NV Dept. of Taxation, fetched 2026-12-04):
- Local levies & Redbook county rates (NRS 361.0445, NRS 361.453, NRS 361.225): FY 2026-2027 Redbook (certified
  June 25, 2026, revised 9/8/2026): 35% assessment ratio, $0.17/$100 state rate ($0.15 + $0.02 SB 502 outside
  $3.64 statutory cap -> $3.66 max), countywide average nominal rates per county.
- Property tax abatement caps (NRS 361.471–361.4735; AB 489): 3% cap on primary residence / qualifying HUD low-income
  rental (NRS 361.4723, 361.4724); general abatement cap up to 8% on other parcels (NRS 361.4722); new construction
  and change-in-use excluded from abatement (Elements pp. 49–50).
- Agricultural & open-space special valuation and 7-year deferred tax recapture (NRS 361A, NRS 361A.140, NRS 361A.230,
  NRS 361A.280): agricultural capitalized-earnings use value + homesite at FCV; non-golf open-space 0.74 discount
  factor; up to 7-year deferred tax recapture upon conversion (Elements pp. 34–38).
- Real improvement depreciation (1.5%/yr up to 50 yrs = 75% max, 25% residual; NRS 361.227), personal property
  200% DDB depreciation with 5% residual (NRS 361.227(4)), and mobile homes (NRS 361.325; Elements pp. 31, 39, 46).
- Centrally assessed real & personal mining property transmitted to county assessors (NRS 362.100(1)(b),
  NRS 361.265; Elements p. 42 & tax.nv.gov/tax-types/property-tax/). -/
def nvPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let baseObj := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else g.household.raw
  let st := TaxKernel.K.«usState».str baseObj
  let stOk := st == "NV" || (st == "" && TaxKernel.K.«usState».str g.household.raw == "NV")
  if !stOk then [] else
  let hasAssets := !(arr (g.raw.getObjValD TaxKernel.K.«assets».name)).isEmpty || !(arr (baseObj.getObjValD TaxKernel.K.«assets».name)).isEmpty
  if hasAssets then [] else
  match baseObj.getObjVal? TaxKernel.K.«nvProperty».name with
  | .ok o@(.obj _) =>
    let propClass := (TaxKernel.K.«propertyClass».str o).toLower
    let county := TaxKernel.K.«county».str o
    let stateE8 : Int := 170000  -- $0.17 / $100 AV (FY 2026-27 Redbook, incl. $0.02 SB 502)
    let capE8 : Int := 3660000   -- $3.64 statutory cap (NRS 361.453) + $0.02 SB 502 outside cap
    let capExemptE8 : Int :=
      match pctE8? o "capExemptRatePer100" with
      | some v => pos v
      | none => 0
    let combinedBaseE8 : Int :=
      match pctE8? o "combinedRatePer100" with
      | some v => min capE8 (max stateE8 (pos v))
      | none =>
        match pctE8? o "localRatePct" with
        | some lr => min capE8 (stateE8 + pos lr)
        | none => nvRedbookRateE8 county
    let totalRateE8 := combinedBaseE8 + capExemptE8
    -- Helper: real improvement depreciation at 1.5%/yr up to 50 yrs (max 75%, residual 25%, NRS 361.227)
    let deprReal (rcn age : Int) : Int :=
      let yrs := min 50 (max 0 age)
      let remPctBps := 10000 - yrs * 150  -- 1.5% = 150 bps/yr, min 2500 bps (25%)
      divR .halfUp (pos rcn * remPctBps) 10000
    -- Compute taxable value based on propertyClass
    let ageYears := pos (TaxKernel.K.«ageYears».int o)
    let landVal := pos (TaxKernel.K.«landValue».int o)
    let rcn := pos (TaxKernel.K.«replacementCostNew».int o)
    let acqCost := pos (TaxKernel.K.«acquisitionCost».int o)
    let fcv := pos (TaxKernel.K.«fullCashValue».int o)
    let mktVal := pos (TaxKernel.K.«marketValue».int o)
    let (taxableVal, classLabel, classCite) : Int × String × String :=
      if propClass == "agricultural" || propClass == "ag" then
        let agUse := pos (TaxKernel.K.«agUseValue».int o)
        let homesite := pos (TaxKernel.K.«homesiteValue».int o)
        let tv := if agUse > 0 || homesite > 0 then agUse + homesite else pos (TaxKernel.K.«taxableValue».int o)
        (tv, "agricultural (NRS 361A.140)",
         "NRS 361A.140; NRS 361A.090; NRS 361.225 (35% AV); NV Dept. of Taxation Elements pp. 34-36; tax year 2026")
      else if propClass == "openspace" || propClass == "open_space" || propClass == "open-space" then
        let tv :=
          if TaxKernel.K.«openSpaceTaxableValue».has o then pos (TaxKernel.K.«openSpaceTaxableValue».int o)
          else divR .halfUp (mktVal * 74) 100
        (tv, "open-space (NRS 361A.230)",
         "NRS 361A.230 (0.74 open-space discount factor); NRS 361.225 (35% AV); NV Dept. of Taxation Elements p. 38; tax year 2026")
      else if propClass == "personalproperty" || propClass == "personal" || propClass == "personal_property" then
        let tv :=
          if TaxKernel.K.«taxableValue».has o then pos (TaxKernel.K.«taxableValue».int o)
          else if TaxKernel.K.«netPercentGoodPct».has o then
            let pctE8 := match pctE8? o "netPercentGoodPct" with | some v => max 5000000 (min 100000000 v) | none => 100000000
            divR .halfUp (acqCost * pctE8) 100000000
          else
            let life := pos (TaxKernel.K.«lifeYears».int o)
            nvDdbDepreciate acqCost life ageYears
        (tv, "personal property (NRS 361.227)",
         "NRS 361.227(4); NAC 361.1371-361.1375 (200% DDB, 5% residual); NRS 361.225 (35% AV); NV Dept. of Taxation Elements pp. 31, 39; tax year 2026")
      else if propClass == "mobilehome" || propClass == "mobile_home" || propClass == "manufactured" then
        let tv :=
          if TaxKernel.K.«taxableValue».has o then pos (TaxKernel.K.«taxableValue».int o)
          else if TaxKernel.K.«netPercentGoodPct».has o then
            let baseCost := if acqCost > 0 then acqCost else rcn
            let pctE8 := match pctE8? o "netPercentGoodPct" with | some v => max 5000000 (min 100000000 v) | none => 100000000
            divR .halfUp (baseCost * pctE8) 100000000
          else if rcn > 0 then
            let depVal := landVal + deprReal rcn ageYears
            if fcv > 0 then min depVal fcv else depVal
          else
            let life := pos (TaxKernel.K.«lifeYears».int o)
            nvDdbDepreciate acqCost life ageYears
        (tv, "mobile home (NRS 361.325)",
         "NRS 361.325; NRS 361.227 (1.5%/yr depreciation up to 50 yrs, 25% residual); NRS 361.225 (35% AV); NV Dept. of Taxation Elements pp. 31, 39; tax year 2026")
      else if propClass == "mining" then
        let tv :=
          if TaxKernel.K.«taxableValue».has o then pos (TaxKernel.K.«taxableValue».int o)
          else
            let realPart :=
              if TaxKernel.K.«realTaxableValue».has o then pos (TaxKernel.K.«realTaxableValue».int o)
              else if rcn > 0 || landVal > 0 then landVal + deprReal rcn ageYears
              else 0
            let persPart :=
              if TaxKernel.K.«personalTaxableValue».has o then pos (TaxKernel.K.«personalTaxableValue».int o)
              else if acqCost > 0 then nvDdbDepreciate acqCost (pos (TaxKernel.K.«lifeYears».int o)) ageYears
              else 0
            realPart + persPart
        (tv, "centrally assessed mining property (NRS 362.100(1)(b))",
         "NRS 362.100(1)(b); NRS 361.265; NRS 361.225 (35% AV); NV Dept. of Taxation Elements p. 42 & tax.nv.gov/tax-types/property-tax/; tax year 2026")
      else
        let tv :=
          if TaxKernel.K.«taxableValue».has o then pos (TaxKernel.K.«taxableValue».int o)
          else if rcn > 0 || landVal > 0 then
            let depVal := landVal + deprReal rcn ageYears
            if fcv > 0 then min depVal fcv else depVal
          else mktVal
        (tv, "ad valorem (Redbook)",
         "NRS 361.0445; NRS 361.225 (35% AV); NRS 361.453 ($3.64 cap + $0.02 SB 502); FY 2026-27 Redbook; tax year 2026")
    -- Assessed value = 35% of taxable value (NRS 361.225) unless explicit assessedValue given
    let existingAV : Int :=
      if TaxKernel.K.«assessedValue».has o then pos (TaxKernel.K.«assessedValue».int o)
      else divR .halfUp (taxableVal * 35) 100
    let newAV : Int :=
      if TaxKernel.K.«newAssessedValue».has o then pos (TaxKernel.K.«newAssessedValue».int o)
      else divR .halfUp (pos (TaxKernel.K.«newTaxableValue».int o) * 35) 100
    let exemptAV := pos (TaxKernel.K.«exemptAssessedValue».int o)
    let netExistingAV := max 0 (existingAV - exemptAV)
    let totalAV := netExistingAV + newAV
    if totalAV <= 0 then [] else
    -- Nominal tax & AB 489 partial abatement (NRS 361.471–361.4735)
    let nominalExisting := divR .halfUp (netExistingAV * combinedBaseE8) 100000000
    let priorTax := pos (TaxKernel.K.«priorYearTax».int o)
    let firstYear := TaxKernel.K.«firstYearOnRoll».bool o
    let changeInUse := TaxKernel.K.«changeInUse».bool o
    let isPrimary := TaxKernel.K.«primaryResidence».bool o || TaxKernel.K.«qualifyingRental».bool o
    let generalCapE8 : Int :=
      match pctE8? o "generalCapPct" with
      | some v => min 8000000 (max 0 v)
      | none => 8000000  -- 8% statutory ceiling (NRS 361.4722)
    let capPctE8 : Int := if isPrimary then min 3000000 generalCapE8 else generalCapE8
    let (abatedExisting, abatementAmt, abateNote) : Int × Int × String :=
      if priorTax > 0 && !firstYear && !changeInUse then
        let capFactorE8 := 100000000 + capPctE8
        let capped := divR .halfUp (priorTax * capFactorE8) 100000000
        if nominalExisting > capped then
          (capped, nominalExisting - capped,
           s!"AB 489 abatement (NRS 361.4722-361.4724): prior {priorTax}, cap {capPctE8} x 1e-8, capped {capped}, abated {nominalExisting - capped}")
        else
          (nominalExisting, 0, s!"AB 489 cap not triggered (nominal {nominalExisting} <= capped {capped})")
      else
        (nominalExisting, 0, "no prior-year abatement applied")
    let capExemptTax := divR .halfUp (netExistingAV * capExemptE8) 100000000
    let newPropTax := divR .halfUp (newAV * totalRateE8) 100000000
    let totalDue := abatedExisting + capExemptTax + newPropTax
    let stateDue := if totalRateE8 > 0 then divR .halfUp (totalDue * stateE8) totalRateE8 else 0
    let localDue := max 0 (totalDue - stateDue)
    let countyLbl := if county == "" then "statewide average" else county
    let cite := s!"{classCite}; FY 2026-27 Redbook ({countyLbl} rate {combinedBaseE8} x 1e-8); {abateNote}"
    let mainCharges : List Charge :=
      (if stateDue <= 0 then [] else
        [charge .propertyRecurrent s!"Nevada state property tax ({classLabel})" totalAV id
          (fun _ => stateDue) (level := .state)
          (statute := s!"{cite}; taxable {taxableVal}, AV {totalAV}, state $0.17/$100")]) ++
      (if localDue <= 0 then [] else
        [charge .propertyRecurrent s!"Nevada local property tax ({classLabel})" totalAV id
          (fun _ => localDue) (level := .local)
          (statute := s!"{cite}; taxable {taxableVal}, AV {totalAV}, abatement {abatementAmt}")])
    -- Deferred tax recapture upon conversion of agricultural / open-space land (NRS 361A.280, up to 7 years)
    let converted := TaxKernel.K.«convertedToHigherUse».bool o
    let isAgOrOpen := propClass == "agricultural" || propClass == "ag" ||
                      propClass == "openspace" || propClass == "open_space" || propClass == "open-space"
    let recaptureCharges : List Charge :=
      if isAgOrOpen && converted && mktVal > taxableVal then
        let yrs := if TaxKernel.K.«deferredYears».has o then min 7 (max 0 (pos (TaxKernel.K.«deferredYears».int o))) else 7
        let mktAV := divR .halfUp (mktVal * 35) 100
        let mktAnnualTax := divR .halfUp (mktAV * totalRateE8) 100000000
        let useAnnualTax := divR .halfUp (existingAV * totalRateE8) 100000000
        let annualDiff := max 0 (mktAnnualTax - useAnnualTax)
        let recaptureTotal :=
          if TaxKernel.K.«deferredTaxOverride».has o then pos (TaxKernel.K.«deferredTaxOverride».int o)
          else yrs * annualDiff
        if recaptureTotal <= 0 then [] else
        [charge .propertyRecurrent "Nevada deferred property tax recapture (NRS 361A.280)" (mktAV - existingAV) id
          (fun _ => recaptureTotal) (level := .local)
          (statute := s!"NRS 361A.280 (7-year deferred tax recapture); NV Dept. of Taxation Elements pp. 35, 38; market AV {mktAV}, use AV {existingAV}, annual diff {annualDiff}, years {yrs}; tax year 2026")]
      else []
    mainCharges ++ recaptureCharges
  | _ => []

def engineCharges (table : List (String × PropertyParams)) (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let assetCharges := (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j, i) =>
    -- model review, 2 Dec 2026 (CALC-US-1): a record without a region lies in the state the household states (not California:
    -- that stays with the Los Angeles default of UsGlobal/Transfers.lean)
    let r0 := TaxKernel.K.«region».str j
    let hst0 := TaxKernel.K.«usState».str g.household.raw
    let r := if r0 == "" && isStateCode hst0 && hst0 != "CA" then hst0 else r0
    if !isRealty (TaxKernel.K.«kind».str j) || !isStateCode r then [] else
    match lookup table r with
    | none => []
    | some p =>
      if deferred p h j then [] else
      let c := compute p g j (mainHome g == some i)
      let v := pos (TaxKernel.K.«value».int j)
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
  assetCharges ++ sdPropertyClassCharges g ++ miPropertyCharges g ++ nvPropertyCharges g

def engineNotes (table : List (String × PropertyParams)) (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let ps := (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).filterMap fun j =>
    -- model review, 2 Dec 2026 (CALC-US-1): a record without a region lies in the state the household states (not California:
    -- that stays with the Los Angeles default of UsGlobal/Transfers.lean)
    let r0 := TaxKernel.K.«region».str j
    let hst0 := TaxKernel.K.«usState».str g.household.raw
    let r := if r0 == "" && isStateCode hst0 && hst0 != "CA" then hst0 else r0
    if !isRealty (TaxKernel.K.«kind».str j) || !isStateCode r then none else
    match lookup table r with
    | some p => if deferred p h j then none else some (p, TaxKernel.K.«localRatePct».has j)
    | none => none
  let uniq := ps.foldl (fun acc q => if acc.any (·.1.state == q.1.state) then acc else acc ++ [q]) []
  uniq.map fun (p, given) =>
    s!"4100 grade C: {p.stateName} 2026 property tax by the parameter engine (UsGlobal/PropertyEngine26.lean): " ++
      (if given then "local levies at the localRatePct given for the parcel; "
       else if p.defaultEffE8 > 0 then "no localRatePct given: local levies at the published state average effective rate on market value (the county, city and school rates of the parcel decide the real figure); "
       else "no localRatePct given and no published state average rate: local levies not charged (this is not a zero liability); ") ++
      "assessment caps, freezes, circuit breakers and levy limits are not modelled unless the parcel's assessed value is given" ++
      (if p.notModelled.isEmpty then "" else "; not modelled: " ++ "; ".intercalate p.notModelled)

end UsGlobal.PropertyEngine26
