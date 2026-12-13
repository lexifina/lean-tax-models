import UsGlobal.UsState
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.Sub

/-!
# United States: 2026 state excises on household consumption, parameter engine (nix plan, 30 Nov 2026)

`engineCharges table g` prices each state's excises on the household's `consumption` lines from one `ExciseParams`
record per state (schema `uscov/nonincome/excise/SCHEMA.md`; records generated into
`UsGlobal/ExciseParams26.lean` by `excise/gen.py`; a state is in the table only when its worked cases match on a kept
build). The excise is borne by the household as a consumer (inside the price), as the federal excises are.

* The state of a line: its `region` when that is a two-letter state code, else the household's `usState`.
* Quantities are the kernel's: thousandths of a cigarette, thousandths of a litre (millilitres) of beverage or fuel.
* cigarettes: dollars per pack of 20; beer, wine, spirits: dollars per gallon (or per 31-gallon barrel, or per proof
  gallon), the first tier whose `maxAbvBp` (0 = no bound) is at least the line's `abvBp`; gasoline (good `petrol`,
  not `sub: aviationGasoline`) and diesel: dollars per gallon in force on the line's `date` (else the input's `date`,
  else 1 January 2026); cannabis (good `other`, `sub: cannabis`): a percentage of the retail price, the line's
  `taxExclusivePrice` when given, else the amount taken as price plus this excise; other tobacco (good
  `tobaccoOther`): a percentage of the line's `wholesalePrice`, charged only when that key is given.
* Lines that carry a statutory-event key of an existing rule (`cigaretteDistributionState`, `alcoholSaleState`,
  `fuelTaxState`, ...) or a state's `deferKeys` are left to that rule.
Each line's tax is rounded half up to the dollar.
-/

namespace UsGlobal.ExciseEngine26
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

/-- A per-unit rate: dollars x 10^6 per `perGallons` gallons (1, or 31 for a barrel), on proof gallons when `proof`. -/
structure Tier where
  maxAbvBp : Int := 0
  rateMicro : Int := 0
  perGallons : Int := 1
  proof : Bool := false
  deriving Inhabited

/-- A fuel rate in force from `fromKey` (YYYYMMDD): dollars x 10^6 per gallon. -/
structure Period where
  fromKey : Nat := 20260101
  rateMicro : Int := 0
  deriving Inhabited

structure ExciseParams where
  /-- L057 D5: the jurisdiction (was its USPS code as a String) -/
  state : UsState
  stateName : String
  /-- dollars x 10^6 per pack of 20 cigarettes (0 = none) -/
  cigPack : Int := 0
  cigCite : String := ""
  beer : List Tier := []
  beerCite : String := ""
  wine : List Tier := []
  wineCite : String := ""
  spirits : List Tier := []
  spiritsCite : String := ""
  gasoline : List Period := []
  gasCite : String := ""
  diesel : List Period := []
  dieselCite : String := ""
  /-- cannabis retail excise, fraction of the retail price x 10^8 (0 = none) -/
  cannabisE8 : Int := 0
  cannabisCite : String := ""
  /-- other tobacco, fraction of the wholesale price x 10^8 (0 = none) -/
  otpE8 : Int := 0
  otpCite : String := ""
  deferKeys : List String := []
  cites : String := ""
  notModelled : List String := []
  deriving Inhabited

def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- litres per US gallon x 10^9 -/
def galL : Int := 3785411784

/-- Event keys of the existing statutory-event rules (Consumption.lean, MoFuel, MoTobacco, MoFuelRefund). -/
def eventKeys : List String :=
  ["cigaretteDistributionState", "cigaretteDistributionEvent", "alcoholSaleState", "alcoholSellerRole",
   "fuelTaxState", "fuelTaxEvent", "usMoFuelCategory", "usMoOtpCategory", "usMoRefundFuelCategory"]

def isStateCode (s : String) : Bool := s.length == 2 && s.all Char.isUpper

def lineState (h j : Json) : String :=
  let r := TaxKernel.K.«region».str j
  if isStateCode r then r else TaxKernel.K.«usState».str h

def lineDate (g : CanonGlobal) (j : Json) : Nat :=
  match dateKey? (TaxKernel.K.«date».str j) with
  | some k => k
  | none => (dateKey? (TaxKernel.K.«date».str g.raw)).getD 20260101

def tierFor (ts : List Tier) (abv : Int) : Option Tier :=
  ts.find? (fun t => t.maxAbvBp <= 0 || abv <= t.maxAbvBp)

/-- Tax on `ml` millilitres at a tier, whole dollars half up. -/
def tierTax (t : Tier) (ml abv : Int) : Int :=
  if t.proof then divR .halfUp (pos ml * t.rateMicro * 2 * pos abv) (galL * t.perGallons * 10000)
  else divR .halfUp (pos ml * t.rateMicro) (galL * t.perGallons)

def periodRate (ps : List Period) (d : Nat) : Int :=
  (ps.foldl (fun (acc : Option Period) p => if p.fromKey <= d then some p else acc) none).elim
    ((ps.head?.map (·.rateMicro)).getD 0) (·.rateMicro)

def mk (p : ExciseParams) (what : String) (s : Spend) (i : Nat) (cite detail : String) (amt : Int) : Charge :=
  charge .excise s!"{p.stateName} {what}" s.amount (fun _ => s.quantity) (fun _ => amt)
    (event := s!"line {i+1}") (level := .state) (bearer := .consumer)
    (statute := s!"{cite}; tax year 2026; parameter engine ExciseEngine26: {p.state} {detail}")

def lineCharges (p : ExciseParams) (g : CanonGlobal) (s : Spend) (j : Json) (i : Nat) : List Charge :=
  let sub := TaxKernel.K.«sub».str j
  match s.good with
  | .cigarettes =>
    if p.cigPack <= 0 then [] else
    [mk p "cigarette tax" s i p.cigCite s!"{s.quantity} thousandths of a cigarette at {p.cigPack} micro-dollars per pack of 20"
      (divR .halfUp (pos s.quantity * p.cigPack) (20 * 1000 * 1000000))]
  | .beer | .wine | .spirits =>
    let (ts, cite, what) := match s.good with
      | .beer => (p.beer, p.beerCite, "beer tax")
      | .wine => (p.wine, p.wineCite, "wine tax")
      | _ => (p.spirits, p.spiritsCite, "distilled spirits tax")
    match tierFor ts s.abvBp with
    | none => []
    | some t =>
      [mk p what s i cite s!"{s.quantity} ml at {s.abvBp} bp ABV: {t.rateMicro} micro-dollars per {if t.perGallons == 1 then "" else s!"{t.perGallons} "}{if t.proof then "proof " else ""}gallon"
        (tierTax t s.quantity s.abvBp)]
  | .petrol | .diesel =>
    if s.good == .petrol && UsGlobal.UsSub.ofText sub == .«aviationGasoline» then [] else
    let (ps, cite, what) := if s.good == .petrol then (p.gasoline, p.gasCite, "gasoline tax") else (p.diesel, p.dieselCite, "diesel fuel tax")
    if ps.isEmpty then [] else
    let r := periodRate ps (lineDate g j)
    [mk p what s i cite s!"{s.quantity} ml on {lineDate g j} at {r} micro-dollars per gallon"
      (divR .halfUp (pos s.quantity * r) galL)]
  | .tobaccoOther =>
    if p.otpE8 <= 0 || !TaxKernel.K.«wholesalePrice».has j then [] else
    let w := pos (TaxKernel.K.«wholesalePrice».int j)
    [mk p "other tobacco products tax" s i p.otpCite s!"wholesale price {w} at {p.otpE8} x 1e-8"
      (divR .halfUp (w * p.otpE8) 100000000)]
  | .other =>
    if UsGlobal.UsSub.ofText sub != .«cannabis» || p.cannabisE8 <= 0 then [] else
    let amt := if TaxKernel.K.«taxExclusivePrice».has j then divR .halfUp (pos (TaxKernel.K.«taxExclusivePrice».int j) * p.cannabisE8) 100000000
      else divR .halfUp (pos s.amount * p.cannabisE8) (100000000 + p.cannabisE8)
    [mk p "cannabis excise" s i p.cannabisCite s!"retail price {if TaxKernel.K.«taxExclusivePrice».has j then TaxKernel.K.«taxExclusivePrice».int j else s.amount} ({if TaxKernel.K.«taxExclusivePrice».has j then "tax-exclusive" else "amount with this excise inside"}) at {p.cannabisE8} x 1e-8" amt]
  | _ => []

def lookup (table : List (String × ExciseParams)) (st : String) : Option ExciseParams :=
  (table.find? (fun e => e.1 == st)).map (·.2)

def lines (g : CanonGlobal) : List ((Spend × Json) × Nat) :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  if js.length == g.consumption.length then (g.consumption.zip js).zipIdx else []

def engineCharges (table : List (String × ExciseParams)) (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  (lines g).flatMap fun ((s, j), i) =>
    if eventKeys.any (hasKey j ·) then [] else
    match lookup table (lineState h j) with
    | none => []
    | some p => if p.deferKeys.any (fun k => hasKey j k || hasKey h k) then [] else lineCharges p g s j i

def engineNotes (table : List (String × ExciseParams)) (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let ps := (lines g).filterMap fun ((_, j), _) =>
    if eventKeys.any (hasKey j ·) then none else lookup table (lineState h j)
  let uniq := ps.foldl (fun acc p => if acc.any (·.state == p.state) then acc else acc ++ [p]) []
  uniq.map fun p =>
    s!"5121 grade C: {p.stateName} 2026 excises on consumption lines by the parameter engine (UsGlobal/ExciseEngine26.lean), borne by the household inside the price; other tobacco only with wholesalePrice; local excises not modelled" ++
      (if p.notModelled.isEmpty then "" else "; not modelled: " ++ "; ".intercalate p.notModelled)

end UsGlobal.ExciseEngine26
