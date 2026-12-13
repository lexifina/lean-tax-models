import AuGlobal.Y2026.Duty
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Australia 2026: the state of the land, vehicle or employer (30 Nov 2026)

The model's state taxes are those of New South Wales: transfer duty (Duties Act 1997 (NSW)), land tax (Land Tax Act 1956
(NSW)), motor vehicle registration duty and payroll tax (Payroll Tax Act 2007 (NSW)). A State taxes land in that State,
vehicles registered there and wages paid there; NSW's Acts reach only NSW. Before this file a line that put a purchase,
an asset or the household in another State (`region: "QLD"`) got the NSW figure.

For an item in another State or Territory this family removes each charge that names NSW and
- adds that State's own transfer duty on a home, real estate or land purchase, for QLD, VIC, WA, SA, TAS and NT, from
  the statute as in force for 2025-26 and 2026-27 (read 30 Nov 2026):
  * QLD Duties Act 2001 (current as at 22 Oct 2026, legislation.qld.gov.au act-2001-071): Sch. 3 general rate; s. 91 home
    concession ($1 per $100 or part to $350,000; above, $3,500 + Sch. 3 duty less Sch. 3 duty on $350,000); s. 92 + Sch. 4A
    first home other than a new home; s. 92A first new home and s. 92B first-home vacant land (duty less duty on the land:
    nil for a purchase of the home or land alone);
  * VIC Duties Act 2000 (authorised version 141, 2026): s. 28 general rate; s. 57J PPR concession to $550,000; s. 57JA
    first home buyer exemption to $600,000 and concession B x (A - 600 000) / 150 000 to $750,000; nearest dollar, 50 c down;
  * WA Duties Act 2008 (version in force 20 June 2025): Sch. 2 Div. 1 general rate; Div. 2 s. 147 residential concession
    to $200,000 and s. 143 first home owners (metropolitan/Peel: nil to $500,000, $13.63 per $100 to $700,000; elsewhere
    nil to $500,000, $11.89 per $100 to $750,000; vacant land nil to $350,000, $15.39 per $100 to $450,000); for a
    transaction on or after 7 May 2026 the first home owner rates as amended by the Finance Legislation Amendment
    (Housing Affordability) Act 2026 (No. 18 of 2026) s. 28 (`waFirstHome26`);
  * SA Stamp Duties Act 1923 (version 15.9.2026) Sch. 2 cl. 3 (1)(b); s. 71DD (2)(b) new home or land for a home, contract
    on or after 6 June 2024: no duty;
  * TAS Duties Act 2001 s. 29 general rate; s. 57G first home buyer exemption for an established home to $750,000 in the
    eligible period 18 February 2024 to 30 June 2026 (s. 57A);
  * NT Stamp Duty Act 1978 Sch. 1 cl. 1 (2): D = 0.06571441 V^2 + 15 V (V = value / 1 000) to $525,000, then 4.95 %,
    5.75 % from $3,000,000 and 5.95 % from $5,000,000;
- and lists as not modelled the ACT's transfer duty (its rates are set by determination, not read), and every other
  State's land tax, vehicle duty, payroll tax and foreign-purchaser surcharges (no figure, never NSW's).

`home` is read as the purchaser's home (principal place of residence: QLD s. 91, VIC s. 57I, WA s. 147), as the model
reads it; `firstHome` as all purchasers being first home buyers; `newHome` (new key, purchase record) as a new home; WA
`waOutsideMetro` (new key) for land outside the metropolitan and Peel regions.
Input keys read: `purchases[].region|newHome|waOutsideMetro|date`, `assets[].region`, line/household `region` or `state`,
`company.region`. A line with no State other than NSW changes nothing. Wired in the 2026 model only.
-/

namespace AuGlobal.Y2026.States
open TaxKernel TaxKernel.Global Lean

def codes : List String := ["NSW", "VIC", "QLD", "WA", "SA", "TAS", "ACT", "NT"]
def names : List (String × String) :=
  [("NEW SOUTH WALES", "NSW"), ("VICTORIA", "VIC"), ("QUEENSLAND", "QLD"), ("WESTERN AUSTRALIA", "WA"),
   ("SOUTH AUSTRALIA", "SA"), ("TASMANIA", "TAS"), ("AUSTRALIAN CAPITAL TERRITORY", "ACT"),
   ("NORTHERN TERRITORY", "NT"), ("AU-NSW", "NSW"), ("AU-VIC", "VIC"), ("AU-QLD", "QLD"), ("AU-WA", "WA"),
   ("AU-SA", "SA"), ("AU-TAS", "TAS"), ("AU-ACT", "ACT"), ("AU-NT", "NT")]

def codeOf (s : String) : String :=
  let u := s.toUpper
  if codes.contains u then u else (names.lookup u).getD ""

/-- The State of the line (household or line `region`/`state`); "" when none is stated. -/
def lineState (g : CanonGlobal) : String :=
  let cands := [TaxKernel.K.«region».str g.raw, TaxKernel.K.«region».str g.household.raw, TaxKernel.K.«state».str g.raw,
    TaxKernel.K.«state».str g.household.raw]
  ((cands.map codeOf).find? (· != "")).getD ""

def itemState (g : CanonGlobal) (arr : String) (i : Nat) : String :=
  let s := codeOf (strField ((arrField g.raw arr).getD i Json.null) "region")
  if s != "" then s else lineState g

def purState (g : CanonGlobal) (i : Nat) : String := itemState g "purchases" i
def assetState (g : CanonGlobal) (i : Nat) : String := itemState g "assets" i
def companyState (g : CanonGlobal) : String :=
  let s := codeOf g.company.region
  if s != "" then s else lineState g

def other (s : String) : Bool := s != "" && s != "NSW"

def contains (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- The number after `word` in an event ("purchase 2" → 2, "vehicle 1 (asset 3)" with "asset " → 3); 0 if none. -/
def numAfter (ev word : String) : Nat :=
  match ev.splitOn word with
  | _ :: rest :: _ => (String.ofList (rest.toList.takeWhile Char.isDigit)).toNat?.getD 0
  | _ => 0

def landIdx (g : CanonGlobal) : List Nat :=
  (List.range g.assets.length).filter fun i => let k := (g.assets.getD i default).kind; k == .land || k == .realEstate

/-- A NSW charge that the item's State does not owe. -/
def outOfNsw (g : CanonGlobal) (c : Charge) : Bool :=
  if !contains c.tax "NSW" then false
  else if c.oecd == .transactions then
    let n := numAfter c.event "purchase "
    if n == 0 then other (lineState g) else other (purState g (n - 1))
  else if contains c.event "(asset " then other (assetState g (numAfter c.event "(asset " - 1))
  else if c.oecd == .propertyRecurrent then (landIdx g).any (fun i => other (assetState g i))
  else if c.oecd == .payroll then other (companyState g)
  else other (lineState g)

/-! ## The States' transfer duty (whole dollars) -/

/-- `base + rate × ceil((v − lower)/100)` with `rate` in cents per $100 "or part": brackets `(lower, base, cents)`. -/
def per100 (bs : List (Int × Int × Int)) (v : Int) : Int :=
  match (bs.filter fun (l, _, _) => l ≤ v).getLast? with
  | none => 0
  | some (l, b, r) => b + (r * ((v - l + 99) / 100) + 50) / 100

/-- Half-down rounding of `n / d` to the nearest whole number (VIC s. 28 (1): "if that amount is an amount of dollars and
fifty cents, to the nearest whole dollar below"). -/
def roundHalfDown (n d : Int) : Int := (2 * n + d - 1) / (2 * d)

-- QLD Duties Act 2001 Sch. 3
def qldGeneral (v : Int) : Int :=
  per100 [(0, 0, 0), (5000, 0, 150), (75000, 1050, 350), (540000, 17325, 450), (1000000, 38025, 575)] v
-- s. 91 (3)/(5): home concession
def qldHome (v : Int) : Int :=
  if v ≤ 350000 then (v + 99) / 100 else 3500 + qldGeneral v - qldGeneral 350000
-- Sch. 4A concession amount
def qldSch4A (v : Int) : Int :=
  if v < 710000 then 17350 else if v ≥ 800000 then 0 else 17350 - 1735 * (1 + (v - 710000) / 10000)
def qldFirstHome (v : Int) : Int := pos (qldHome v - qldSch4A v)

-- VIC Duties Act 2000 s. 28 (basis points of the value, then rounding)
def vicGeneral (v : Int) : Int :=
  -- in 1/10 000 of a dollar: the rate in basis points times the value
  let u : Int :=
    if v ≤ 25000 then v * 140
    else if v ≤ 130000 then 3500000 + (v - 25000) * 240
    else if v ≤ 960000 then 28700000 + (v - 130000) * 600
    else if v ≤ 2000000 then v * 550
    else 1100000000 + (v - 2000000) * 650
  roundHalfDown u 10000
-- s. 57J PPR concession (value up to $550,000)
def vicPpr (v : Int) : Int :=
  if v > 550000 then vicGeneral v else
  let u : Int :=
    if v ≤ 25000 then v * 140
    else if v ≤ 130000 then 3500000 + (v - 25000) * 240
    else if v ≤ 440000 then 28700000 + (v - 130000) * 500
    else 183700000 + (v - 440000) * 600
  roundHalfDown u 10000
-- s. 57JA first home buyer (PPR)
def vicFirstHome (v : Int) : Int :=
  if v ≤ 600000 then 0 else if v ≤ 750000 then roundHalfDown (vicPpr v * (v - 600000)) 150000 else vicPpr v

-- WA Duties Act 2008 Sch. 2 (dutiable value rounded down to the whole dollar)
def waGeneral (v : Int) : Int :=
  per100 [(0, 0, 190), (120000, 2280, 285), (150000, 3135, 380), (360000, 11115, 475), (725000, 28453, 515)] v
def waResidential (v : Int) : Int :=
  if v ≤ 200000 then per100 [(0, 0, 150), (120000, 1800, 404)] v else waGeneral v
def waFirstHome (v : Int) (outside land : Bool) : Int :=
  if land then (if v ≤ 350000 then 0 else if v ≤ 450000 then per100 [(350000, 0, 1539)] v else waGeneral v)
  else if outside then (if v ≤ 500000 then 0 else if v ≤ 750000 then per100 [(500000, 0, 1189)] v else waGeneral v)
  else (if v ≤ 500000 then 0 else if v ≤ 700000 then per100 [(500000, 0, 1363)] v else waGeneral v)
/-- 2026-11-30: Duties Act 2008 (WA) Sch. 2 Div. 2 as amended by the Finance Legislation Amendment (Housing
Affordability) Act 2026 (No. 18 of 2026) s. 28 (in force 22 Oct 2026; global-law WA record to 29 Oct 2026), one schedule
for the whole State: "If the property does not include a home | $0 - $450 000 $450 001 - $550 000 | Nil $20.14 per $100
or part of $100 above $450 000"; "If the property includes a home | $0 - $600 000 $600 001 - $800 000 | Nil $16.15 per
$100 or part of $100 above $600 000". Sch. 3 cl. 86 (1), 87 (2): the amended provisions apply to a first home owner
concessional transaction that "occurs on or after 7 May 2026", even before commencement day; cl. 86 (2): not to an
agreement entered into before 7 May 2026. Above the cap the general rate. -/
def waFirstHome26 (v : Int) (land : Bool) : Int :=
  if land then (if v ≤ 450000 then 0 else if v ≤ 550000 then per100 [(450000, 0, 2014)] v else waGeneral v)
  else (if v ≤ 600000 then 0 else if v ≤ 800000 then per100 [(600000, 0, 1615)] v else waGeneral v)

-- SA Stamp Duties Act 1923 Sch. 2 cl. 3 (1)(b)
def saGeneral (v : Int) : Int :=
  per100 [(0, 0, 100), (12000, 120, 200), (30000, 480, 300), (50000, 1080, 350), (100000, 2830, 400),
    (200000, 6830, 425), (250000, 8955, 475), (300000, 11330, 500), (500000, 21330, 550)] v

-- TAS Duties Act 2001 s. 29 (1)
def tasGeneral (v : Int) : Int :=
  if v ≤ 0 then 0 else if v ≤ 3000 then 50 else
  per100 [(3000, 50, 175), (25000, 435, 225), (75000, 1560, 350), (200000, 5935, 400), (375000, 12935, 425),
    (725000, 27810, 450)] v

-- NT Stamp Duty Act 1978 Sch. 1 cl. 1 (2), half up to the dollar
def ntGeneral (v : Int) : Int :=
  if v ≤ 0 then 0
  else if v ≤ 525000 then (6571441 * v * v + 1500000000000 * v + 50000000000000) / 100000000000000
  else if v < 3000000 then (v * 495 + 50) / 10000
  else if v < 5000000 then (v * 575 + 50) / 10000
  else (v * 595 + 50) / 10000

def rawPur (g : CanonGlobal) (i : Nat) : Json := (TaxKernel.K.«purchases».arr g.raw).getD i Json.null

/-- Duty and statute for purchase `i` in State `s`; `none` when not modelled. -/
def stateDuty (g : CanonGlobal) (i : Nat) (p : Purchase) (s : String) : Option (Int × String) :=
  let v := p.price
  let home := p.kind == .home
  let land := p.kind == .land
  let newHome := TaxKernel.K.«newHome».bool (rawPur g i)
  let day := (AuGlobal.Property.purDay g i).getD (AuGlobal.Property.ordinaryDay g p)
  if !(p.kind == .home || p.kind == .realEstate || p.kind == .land) then none else
  match s with
  | "QLD" =>
    if home && p.firstHome && newHome then some (0, "Duties Act 2001 (Qld) s. 92A (3): first home, new home (duty less duty on the residential land: nil)")
    else if land && p.firstHome then some (0, "Duties Act 2001 (Qld) s. 92B (3): first home, vacant land (duty less duty on the land: nil)")
    else if home && p.firstHome then some (qldFirstHome v, "Duties Act 2001 (Qld) s. 92 (2) and Sch. 4A: s. 91 home duty less the first-home concession amount")
    else if home then some (qldHome v, "Duties Act 2001 (Qld) s. 91 (3)/(5): home concession ($1 per $100 or part to $350,000; $3,500 + Sch. 3 duty less Sch. 3 duty on $350,000 above)")
    else some (qldGeneral v, "Duties Act 2001 (Qld) s. 24 (2), Sch. 3 general rate")
  | "VIC" =>
    if home && p.firstHome then some (vicFirstHome v, "Duties Act 2000 (Vic) s. 57JA (1)-(3): first home buyer exemption to $600,000, concession to $750,000 (duty on the PPR transfer x (A - 600 000) / 150 000)")
    -- Duties Act 2000 (Vic) s. 60 (1)-(3), s. 60AA (Authorised Version No. 141): a transfer to an eligible pensioner
    -- concession cardholder as principal place of residence is exempt where the dutiable value is not more than
    -- $600 000 (contracts from 1 July 2023), with the concession ((A - $600 000) / $150 000) x B up to $750 000.
    -- The purchase record states it with `pensionerConcessionCard` true.
    else if home && TaxKernel.K.«pensionerConcessionCard».bool (rawPur g i) then some (vicFirstHome v, "Duties Act 2000 (Vic) s. 60 (1)-(3), s. 60AA: eligible pensioner exemption to $600,000, concession to $750,000 (duty x (A - 600 000) / 150 000)")
    else if home then some (vicPpr v, "Duties Act 2000 (Vic) s. 57J PPR concession to $550,000, s. 28 general rate above")
    else some (vicGeneral v, "Duties Act 2000 (Vic) s. 28 (1) general rate")
  | "WA" =>
    let outside := TaxKernel.K.«waOutsideMetro».bool (rawPur g i)
    if p.firstHome && (home || land) && day ≥ 20260507 then some (waFirstHome26 v land, "Duties Act 2008 (WA) s. 143, Sch. 2 Div. 2 first home owner rate as amended by No. 18 of 2026 s. 28 (Sch. 3 cl. 86, 87 (2): transactions on or after 7 May 2026; home nil to $600,000, $16.15 per $100 to $800,000; land nil to $450,000, $20.14 per $100 to $550,000); general rate (Sch. 2 Div. 1) above the cap")
    else if p.firstHome && (home || land) then some (waFirstHome v outside land, "Duties Act 2008 (WA) s. 143, Sch. 2 Div. 2 first home owner rate (version in force 20 June 2025); general rate (Sch. 2 Div. 1) above the cap")
    else if home then some (waResidential v, "Duties Act 2008 (WA) s. 147, Sch. 2 Div. 2 residential concessional rate to $200,000; Sch. 2 Div. 1 general rate above")
    else some (waGeneral v, "Duties Act 2008 (WA) Sch. 2 Div. 1 general rate")
  | "SA" =>
    if p.firstHome && newHome && (home || land) && day ≥ 20240606 then some (0, "Stamp Duties Act 1923 (SA) s. 71DD (2)(b): first home buyer, new home or land for a home, contract on or after 6 June 2024: no duty")
    else some (saGeneral v, "Stamp Duties Act 1923 (SA) Sch. 2 cl. 3 (1)(b)")
  | "TAS" =>
    if home && p.firstHome && !newHome && v ≤ 750000 && 20240218 ≤ day && day ≤ 20260630 then
      some (0, "Duties Act 2001 (Tas) s. 57G: first home buyer, established home to $750,000, eligible period 18.2.2024 to 30.6.2026 (s. 57A)")
    else some (tasGeneral v, "Duties Act 2001 (Tas) s. 29 (1) general rate")
  | "NT" => some (ntGeneral v, "Stamp Duty Act 1978 (NT) Sch. 1 cl. 1 (2)")
  | _ => none

/-- 2026-11-30: each State's aggregation section: dutiable transactions that "together form, evidence, give effect
to or arise from what is, substantially, one arrangement" are "aggregated and treated as a single dutiable transaction" on
the total of their dutiable values: Duties Act 2001 (Qld) s. 30 (1), (2), (5) (a); Duties Act 2000 (Vic) s. 24 (1);
Duties Act 2008 (WA) s. 37 (1), (6) (a), only where all are chargeable at the same rate (s. 37 (3)); Stamp Duties Act
1923 (SA) s. 67 (3) (b); Duties Act 2001 (Tas) s. 22 (1), (3). Input as for NSW (`AuGlobal.Property.purArr`): purchases
in the same State with the same `arrangement`; the whole duty is booked on the group's first record (its date and
flags), a home if any part is one, a first home only if every part is. NT: its aggregation rule not read, not applied. -/
def aggStatute (s : String) : String :=
  match s with
  | "QLD" => "Duties Act 2001 (Qld) s. 30 (1), (2), (5) (a)"
  | "VIC" => "Duties Act 2000 (Vic) s. 24 (1)"
  | "WA" => "Duties Act 2008 (WA) s. 37 (1), (3), (6) (a)"
  | "SA" => "Stamp Duties Act 1923 (SA) s. 67 (3) (b)"
  | "TAS" => "Duties Act 2001 (Tas) s. 22 (1), (3)"
  | _ => ""

def arrGroup (g : CanonGlobal) (i : Nat) (s : String) : List Nat :=
  let a := AuGlobal.Property.purArr g i
  if a == "" || aggStatute s == "" then [i] else
  let grp := (List.range g.purchases.length).filter fun j => AuGlobal.Property.purArr g j == a && purState g j == s
  let ps := grp.map fun j => g.purchases.getD j default
  let p0 := ps.headD default
  if s == "WA" && !(ps.all fun q => q.kind == p0.kind && q.firstHome == p0.firstHome) then [i] else grp

def ownDuty (g : CanonGlobal) : List Charge :=
  (List.range g.purchases.length).filterMap fun i =>
    let p := g.purchases.getD i default
    let s := purState g i
    if !other s then none else
    let grp := arrGroup g i s
    if grp.headD i != i then none else
    let ps := grp.map fun j => g.purchases.getD j default
    let q : Purchase := if grp.length ≤ 1 then p else
      { p with price := isum (ps.map (·.price)), kind := if ps.any (·.kind == .home) then .home else p.kind,
               firstHome := ps.all (·.firstHome), nonResident := ps.any (·.nonResident) }
    (stateDuty g i q s).map fun (d, st) =>
      flatCharge .transactions s!"Transfer duty ({s})" d (event := s!"purchase {i + 1}") (level := .state)
        (statute := if grp.length ≤ 1 then st else
          st ++ "; " ++ aggStatute s ++ ": purchases " ++ ", ".intercalate (grp.map fun j => toString (j + 1)) ++
            " in one arrangement, one dutiable transaction on their total")
        (base := q.price)

/-! ## Vehicle registration duty where the model charged NSW's (a vehicle registered or transferred in the year)

* TAS Duties Act 2001 s. 197: $3 per $100 or part (s. 197 (1)); passenger vehicle (s. 197 (2), (4)): $3 per $100 or
  part to $35,000, $1,050 + $11 per $100 or part above $35,000 to $40,000, $4 per $100 or part of the whole value above
  $40,000; $20 where the value is $600 or less (s. 197 (3)); heavy vehicle (GVM over 4.5 t) $1 per $100 (s. 197 (3B)).
* QLD Duties Act 2001 s. 383 and Sch. 4C: per $100 or part, hybrid or electric $2, 1-4 cylinders $3, 5-6 cylinders
  $3.50, 7 or more $4, plus $2 where the value exceeds $100,000 (GVM up to 4.5 t); needs `cylinders` (new asset key)
  unless the fuel is electric or hybrid. Other States: not modelled (note). -/

def assetJ (g : CanonGlobal) (n : Nat) : Json := (TaxKernel.K.«assets».arr g.raw).getD (n - 1) Json.null

def vehicleDuty (s : String) (a : Json) : Option (Int × String) :=
  let v := pos (TaxKernel.K.«value».int a)
  let kind := (TaxKernel.K.«vehicleKind».str a).toLower
  let fuel := (TaxKernel.K.«fuel».str a).toLower
  let heavy := TaxKernel.K.«gvmKg».int a > 4500 || TaxKernel.K.«massKg».int a > 4500
  let units := (v + 99) / 100
  match s with
  | "TAS" =>
    if heavy then some (units, "Duties Act 2001 (Tas) s. 197 (3B): heavy vehicle $1 per $100 or part")
    else if v ≤ 600 then some (20, "Duties Act 2001 (Tas) s. 197 (3): $20 (dutiable value $600 or less)")
    else if kind == "car" || kind == "passenger" || kind == "" then
      let d := if v ≤ 35000 then 3 * units
        else if v ≤ 40000 then 1050 + 11 * ((v - 35000 + 99) / 100)
        else 4 * units
      some (d, "Duties Act 2001 (Tas) s. 197 (2): passenger vehicle")
    else some (3 * units, "Duties Act 2001 (Tas) s. 197 (1): $3 per $100 or part")
  | "SA" =>
    -- Stamp Duties Act 1923 (SA) Sch. 2 (RevenueSA "Stamp duty on vehicles: rates"): non-commercial $1 per $100 or part to
    -- $1,000 (minimum $5), $10 + $2 to $2,000, $30 + $3 to $3,000, $60 + $4 above; commercial $30 + $3 above $2,000.
    let u := fun (x : Int) => (x + 99) / 100
    let commercial := heavy || ["truck", "van", "ute", "commercial", "bus"].contains kind
    let d := if v ≤ 1000 then max 5 (u v) else if v ≤ 2000 then 10 + 2 * u (v - 1000)
      else if commercial then 30 + 3 * u (v - 2000)
      else if v ≤ 3000 then 30 + 3 * u (v - 2000) else 60 + 4 * u (v - 3000)
    some (d, "Stamp Duties Act 1923 (SA) Sch. 2 (RevenueSA vehicle rates): " ++ (if commercial then "commercial" else "non-commercial"))
  | "QLD" =>
    let cyl := TaxKernel.K.«cylinders».int a
    let rate : Option Int :=
      if fuel == "electric" || fuel == "hybrid" || fuel == "phev" then some 200
      else if cyl ≥ 1 && cyl ≤ 4 then some 300 else if cyl == 5 || cyl == 6 then some 350
      else if cyl ≥ 7 then some 400 else none
    rate.map fun r =>
      let extra := if v > 100000 && !heavy then 200 else 0
      ((r + extra) * units / 100, "Duties Act 2001 (Qld) s. 383 (1), Sch. 4C" ++ (if extra > 0 then "; s. 383 (1)(b): +$2 per $100 above $100,000" else ""))
  | _ => none

def ownVehicleDuty (g : CanonGlobal) (out : List Charge) : List Charge :=
  (out.filter fun c => c.oecd == .useOfGoods && contains c.event "(asset ").filterMap fun c =>
    let n := numAfter c.event "(asset "
    let s := assetState g (n - 1)
    (vehicleDuty s (assetJ g n)).map fun (d, st) =>
      flatCharge .useOfGoods s!"Motor vehicle registration duty ({s})" d (event := c.event) (level := .state)
        (statute := st) (base := pos (TaxKernel.K.«value».int (assetJ g n)))

/-! ## Land tax on land in VIC and TAS (real estate and land other than the home, as the NSW rule takes it)

* VIC Land Tax Act 2005 (authorised version 086, 2026) Sch. 1 Part 1 cl. 1.6, Table 1.6 (each year 2024-2033): nil below
  $50,000; $500 to $100,000; $975 to $300,000; $1,350 + 0.3 % above $300,000; $2,250 + 0.6 % above $600,000; $4,650 +
  0.9 % above $1,000,000; $11,850 + 1.65 % above $1,800,000; $31,650 + 2.65 % above $3,000,000 (general rates; trusts,
  absentee owners and the vacant residential land tax not modelled).
* TAS Land Tax Rating Act 2000 Sch. 1 (as amended by No. 5 of 2024, from 1 July 2024): nil below $125,000; $50 + 0.45 %
  above $125,000; $1,737.50 + 1.5 % above $500,000.
The value is the asset's statutory value (`assessed`, the land or site value, else the market value). Other States:
not modelled (SA thresholds are set by Gazette notice; QLD, WA, ACT not read). -/

def vicLandTax (v : Int) : Int :=
  if v < 50000 then 0 else if v < 100000 then 500 else if v < 300000 then 975
  else if v < 600000 then 1350 + (v - 300000) * 30 / 10000
  else if v < 1000000 then 2250 + (v - 600000) * 60 / 10000
  else if v < 1800000 then 4650 + (v - 1000000) * 90 / 10000
  else if v < 3000000 then 11850 + (v - 1800000) * 165 / 10000
  else 31650 + (v - 3000000) * 265 / 10000

def tasLandTax (v : Int) : Int :=
  if v < 125000 then 0 else if v < 500000 then 50 + (v - 125000) * 45 / 10000
  else (173750 + (v - 500000) * 15 / 10) / 100

/-! ### More State land tax, payroll tax and insurance duty (3 Dec 2026)

Read on the State revenue offices' pages and the Tasmanian Acts (3 Dec 2026):
* QLD Land Tax Act 2010 Schs. 1-3 (Queensland Revenue Office, "Calculate land tax": individual, company and trust,
  absentee): individuals nil below $600,000, $500 + 1 c per $1 above $600,000, $4,500 + 1.65 c above $1M, $37,500 + 1.25 c
  above $3M, $62,500 + 1.75 c above $5M, $150,000 + 2.25 c above $10M; companies and trustees nil below $350,000,
  $1,450 + 1.7 c, $33,750 + 1.5 c above $2.25M, $75,000 + 2.25 c above $5M, $187,500 + 2.75 c above $10M; absentees as
  companies to $5M, then $75,000 + 2.0 c and $175,000 + 2.5 c above $10M, plus the absentee surcharge (taxable value -
  $350,000) x 3 %.
* VIC Land Tax Act 2005 Sch. 1 (SRO "Land tax current rates", from the 2024 land tax year): trust surcharge rates
  (nil below $25,000; $82 / $676 / $1,338 + 0.375 %; $1,901 + 0.675 % above $250,000; $4,263 + 0.975 % above $600,000;
  $8,163 + 1.275 % above $1M; $18,363 + 1.1072 % above $1.8M; $31,650 + 2.65 % above $3M); absentee owner surcharge
  4 % of the taxable value.
* SA Land Tax Act 1936 (RevenueSA "Rates and thresholds"): 2025-26 (the model's 2026) general rates nil to $833,000,
  50 c per $100 or part above, $2,525 + $1 above $1,338,000, $8,605 + $2 above $1,946,000, $32,005 + $2.40 above
  $3,116,000; trust rates $125 + 50 c above $25,000, $4,165 + $1 above $833,000, $9,215 + $1.50 above $1,338,000,
  $18,335 + $2.40 above $1,946,000, $46,415 + $2.40 above $3,116,000; 2026-27 (2027) with the 2026-27 thresholds.
* TAS Land Tax Rating Act 2000 s. 6A: land on which foreign investor land tax is payable (Land Tax Act 2000) bears 2 % of
  its assessed land value.
* SA Payroll Tax Act 2009 (RevenueSA): from 1 Jan 2019 nil when Australian wages are $1.5M or less, a rate rising from 0 %
  to 4.95 % between $1.5M and $1.7M (read as linear), 4.95 % above; deduction $600,000 a year.
* TAS Payroll Tax Act 2008 (SRO Tasmania "Rates and thresholds", 2025-26 and 2026-27): nil to $1,250,000, 4 % to
  $2,000,000, 6.1 % above.
* QLD Duties Act 2001 Ch. 8 (QRO "Insurance duty rates"): general insurance 9 % of the premium; CTP 10 c; term life 5 % of
  the first year's premium; other life 0.05 % of the first $2,000 of the sum insured and 0.1 % of the rest; WorkCover 5 %.
* TAS Duties Act 2001 s. 166: 10 % of the premium; s. 174: life $0.10 per $200 or part to $2,000, then $1 + $0.20 per
  $200 or part; term 5 % of the first year's premium; mortgage insurance 2 %.
Keys: `assets[].ownerKind` ("trust"), `assets[].foreignOwner` (absentee / foreign owner); a company line takes the company
rates; `company.payroll` = annual Australian wages all paid in the State; `documents[]` of kind `insurancePolicy` with
`region`, `class` (general, ctp, term, life, accident, mortgage), `premium` (or `amount`) and `sumInsured`. -/

def qldLandInd (v : Int) : Int :=
  if v < 600000 then 0 else if v < 1000000 then 500 + (v - 600000) / 100
  else if v < 3000000 then 4500 + (v - 1000000) * 165 / 10000
  else if v < 5000000 then 37500 + (v - 3000000) * 125 / 10000
  else if v < 10000000 then 62500 + (v - 5000000) * 175 / 10000
  else 150000 + (v - 10000000) * 225 / 10000

def qldLandCo (absentee : Bool) (v : Int) : Int :=
  if v < 350000 then 0 else if v < 2250000 then 1450 + (v - 350000) * 170 / 10000
  else if v < 5000000 then 33750 + (v - 2250000) * 150 / 10000
  else if v < 10000000 then 75000 + (v - 5000000) * (if absentee then 200 else 225) / 10000
  else (if absentee then 175000 else 187500) + (v - 10000000) * (if absentee then 250 else 275) / 10000

def vicTrustLandTax (v : Int) : Int :=
  if v < 25000 then 0 else if v < 50000 then 82 + (v - 25000) * 375 / 100000
  else if v < 100000 then 676 + (v - 50000) * 375 / 100000
  else if v < 250000 then 1338 + (v - 100000) * 375 / 100000
  else if v < 600000 then 1901 + (v - 250000) * 675 / 100000
  else if v < 1000000 then 4263 + (v - 600000) * 975 / 100000
  else if v < 1800000 then 8163 + (v - 1000000) * 1275 / 100000
  else if v < 3000000 then 18363 + (v - 1800000) * 11072 / 1000000
  else 31650 + (v - 3000000) * 265 / 10000

/-- SA: base + cents per $100 or part of the excess over each threshold (bands: threshold, base, cents). -/
def saBands (bs : List (Int × Int × Int)) (v : Int) : Int :=
  match (bs.filter fun (t, _, _) => v > t).getLast? with
  | some (t, b, c) => b + c * ((v - t + 99) / 100) / 100
  | none => 0

def saLandTax (year : Nat) (trust : Bool) (v : Int) : Int :=
  if year ≤ 2026 then
    if trust then saBands [(25000, 125, 50), (833000, 4165, 100), (1338000, 9215, 150), (1946000, 18335, 240), (3116000, 46415, 240)] v
    else saBands [(833000, 0, 50), (1338000, 2525, 100), (1946000, 8605, 200), (3116000, 32005, 240)] v
  else
    if trust then saBands [(25000, 125, 50), (936000, 4680, 100), (1504000, 10360, 150), (2188000, 20620, 240), (3504000, 52204, 240)] v
    else saBands [(936000, 0, 50), (1504000, 2840, 100), (2188000, 9680, 200), (3504000, 36000, 240)] v

def assetRaw (g : CanonGlobal) (i : Nat) : Json := (TaxKernel.K.«assets».arr g.raw).getD i Json.null

def ownLandTax (g : CanonGlobal) : List Charge :=
  let idxIn := fun (s : String) => (landIdx g).filter (fun i => assetState g i == s)
  let valOf := fun (is : List Nat) => isum (is.map (fun i => (g.assets.getD i default).statutoryValue))
  let trustI := fun (i : Nat) => TaxKernel.K.«ownerKind».str (assetRaw g i) == "trust"
  let foreignI := fun (i : Nat) => TaxKernel.K.«foreignOwner».bool (assetRaw g i)
  let co := g.entity == .company
  let vicIs := idxIn "VIC"
  let vicT := valOf (vicIs.filter trustI)
  let vicG := valOf (vicIs.filter (fun i => !trustI i))
  let vicAbs := valOf (vicIs.filter foreignI)
  let tasIs := idxIn "TAS"
  let tas := valOf tasIs
  let tasF := valOf (tasIs.filter foreignI)
  let qldIs := idxIn "QLD"
  let qld := valOf qldIs
  let qldAbs := !co && qldIs.any foreignI
  let saIs := idxIn "SA"
  let saT := valOf (saIs.filter trustI)
  let saG := valOf (saIs.filter (fun i => !trustI i))
  let ch := fun (nm : String) (amt base : Int) (st : String) =>
    if amt > 0 then [flatCharge .propertyRecurrent nm amt (level := .state) (base := base) (statute := st)] else []
  (if vicG > 0 then [flatCharge .propertyRecurrent "Land tax (VIC)" (vicLandTax vicG) (level := .state) (base := vicG)
      (statute := "Land Tax Act 2005 (Vic) s. 35, Sch. 1 Part 1 cl. 1.6 Table 1.6 (2024-2033 general rates)")] else [])
  ++ ch "Land tax, trust surcharge rates (VIC)" (vicTrustLandTax vicT) vicT "Land Tax Act 2005 (Vic) Sch. 1 trust surcharge rates (SRO, from the 2024 land tax year)"
  ++ ch "Land tax, absentee owner surcharge (VIC)" (vicAbs * 4 / 100) vicAbs "Land Tax Act 2005 (Vic) absentee owner surcharge 4 % (SRO, from the 2024 land tax year)"
  ++ (if tas > 0 then [flatCharge .propertyRecurrent "Land tax (TAS)" (tasLandTax tas) (level := .state) (base := tas)
      (statute := "Land Tax Rating Act 2000 (Tas) s. 6, Sch. 1 (from 1 July 2024)")] else [])
  ++ ch "Foreign investor land tax (TAS)" (tasF * 2 / 100) tasF "Land Tax Rating Act 2000 (Tas) s. 6A (2): 2 % of the assessed land value (from 1 July 2022)"
  ++ ch "Land tax (QLD)" (if co || qldAbs then qldLandCo qldAbs qld else qldLandInd qld) qld
       (if qldAbs then "Land Tax Act 2010 (Qld) Sch. 3 (absentees, QRO)" else if co then "Land Tax Act 2010 (Qld) Sch. 2 (companies and trustees, QRO)" else "Land Tax Act 2010 (Qld) Sch. 1 (individuals, QRO)")
  ++ ch "Land tax, absentee surcharge (QLD)" (if qldAbs then pos (qld - 350000) * 3 / 100 else 0) qld "Land Tax Act 2010 (Qld): absentee surcharge 3 % of the taxable value above $350,000 (QRO)"
  ++ ch "Land tax (SA)" (saLandTax g.year false saG) saG (if g.year ≤ 2026 then "Land Tax Act 1936 (SA): 2025-26 general rates (RevenueSA)" else "Land Tax Act 1936 (SA): 2026-27 general rates (RevenueSA)")
  ++ ch "Land tax, trust rates (SA)" (saLandTax g.year true saT) saT (if g.year ≤ 2026 then "Land Tax Act 1936 (SA): 2025-26 trust rates (RevenueSA)" else "Land Tax Act 1936 (SA): 2026-27 trust rates (RevenueSA)")

def saPayroll (w : Int) : Int :=
  if w ≤ 1500000 then 0
  else if w < 1700000 then 495 * (w - 1500000) * (w - 600000) / (200000 * 10000)
  else 495 * (w - 600000) / 10000

def tasPayroll (w : Int) : Int :=
  pos (min w 2000000 - 1250000) * 4 / 100 + pos (w - 2000000) * 61 / 1000

def ownPayrollSaTas (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let s := companyState g
  let w := g.company.payroll
  let t := if s == "SA" then saPayroll w else if s == "TAS" then tasPayroll w else 0
  if t ≤ 0 then [] else
  [flatCharge .payroll s!"Payroll tax ({s})" t (level := .state) (bearer := .entity) (base := w)
    (statute := if s == "SA" then "Payroll Tax Act 2009 (SA) Sch. 1 (RevenueSA): nil to $1.5M, 0-4.95 % to $1.7M, 4.95 %; deduction $600,000"
      else "Payroll Tax Act 2008 (Tas) (SRO Tasmania 2025-26 / 2026-27): nil to $1,250,000, 4 % to $2,000,000, 6.1 % above")]

def insuranceDuty (s cls : String) (premium sumIns : Int) : Option (Int × String) :=
  let pct := fun (bp : Int) => divR .halfUp (premium * bp) 10000
  match s with
  | "QLD" =>
    if cls == "ctp" then none
    else if cls == "term" then some (pct 500, "Duties Act 2001 (Qld) Ch. 8: term life 5 % of the first year's premium (QRO)")
    else if cls == "life" then some (divR .halfUp (min sumIns 2000 * 5 + pos (sumIns - 2000) * 10) 10000, "Duties Act 2001 (Qld) Ch. 8: life 0.05 % of the first $2,000 and 0.1 % of the rest of the sum insured (QRO)")
    else if cls == "accident" then some (pct 500, "Duties Act 2001 (Qld) Ch. 8: WorkCover accident insurance 5 % of the net premium (QRO)")
    else some (pct 900, "Duties Act 2001 (Qld) Ch. 8: general insurance (class 1 and 2) 9 % of the premium (QRO)")
  | "TAS" =>
    if cls == "term" then some (pct 500, "Duties Act 2001 (Tas) s. 174 (2): 5 % of the first year's premium")
    else if cls == "mortgage" then some (pct 200, "Duties Act 2001 (Tas) s. 174 (3): 2 % of the premium")
    else if cls == "life" then
      let u := fun (x : Int) => (x + 199) / 200
      some (if sumIns ≤ 2000 then divR .halfUp (10 * u sumIns) 100 else divR .halfUp (100 + 20 * u (sumIns - 2000)) 100,
        "Duties Act 2001 (Tas) s. 174 (1): $0.10 per $200 or part to $2,000; $1 + $0.20 per $200 or part above")
    else some (pct 1000, "Duties Act 2001 (Tas) s. 166: 10 % of the premium")
  | _ => none

def ownInsuranceDuty (g : CanonGlobal) : List Charge :=
  ((TaxKernel.K.«documents».arr g.raw).toList.zipIdx).filterMap fun (d, i) =>
    if TaxKernel.K.«kind».str d != "insurancePolicy" then none else
    let s := codeOf (let r := TaxKernel.K.«region».str d; if r == "" then lineState g else r)
    let premium := pos (let p := TaxKernel.K.«premium».int d; if p != 0 then p else TaxKernel.K.«amount».int d)
    match insuranceDuty s (TaxKernel.K.«class».str d).toLower premium (pos (TaxKernel.K.«sumInsured».int d)) with
    | some (t, st) => if t ≤ 0 then none else
        some (flatCharge .transactions s!"Insurance duty ({s})" t (event := s!"document {i + 1}") (level := .state) (base := premium) (statute := st))
    | none => none

/-- Queensland payroll tax and mental health levy of a year, whole dollars (model review, 2 Dec 2026). Payroll Tax Act 1971
(Qld) Part 2: rate 4.75 % for an employer paying $6.5 million or less in Australian taxable wages, 4.95 % above; the
annual deduction of $1,300,000 falls by $1 for every $7 of wages above $1,300,000 and is nil from $10,400,000; mental
health levy 0.25 % of wages above $10 million plus 0.5 % of wages above $100 million. Read on the Queensland Revenue
Office pages "Payroll tax rates and thresholds", "Deductions" and "Calculating the mental health levy" (2 Dec 2026).
`company.payroll` is read as the annual Australian taxable wages of a non-group employer, all paid in Queensland; the
1 % regional discount is not applied (no input states a regional employer). Returns (tax, levy). -/
def qldPayroll (w : Int) : Int × Int :=
  let ded7 := pos (7 * 1300000 - pos (w - 1300000))
  let taxable7 := pos (7 * w - ded7)
  let rate : Int := if w ≤ 6500000 then 475 else 495
  (taxable7 * rate / 70000, (pos (w - 10000000) * 25 + pos (w - 100000000) * 50) / 10000)

def ownPayroll (g : CanonGlobal) : List Charge :=
  if g.entity != .company || companyState g != "QLD" then [] else
  let (t, l) := qldPayroll g.company.payroll
  (if t > 0 then [flatCharge .payroll "Payroll tax (QLD)" t (level := .state) (bearer := .entity) (base := g.company.payroll)
      (statute := "Payroll Tax Act 1971 (Qld) Part 2: 4.75 % (4.95 % above $6.5 million of wages) on wages less the deduction of $1,300,000 reduced by $1 for every $7 above $1,300,000")] else [])
  ++ (if l > 0 then [flatCharge .payroll "Mental health levy (QLD)" l (level := .state) (bearer := .entity) (base := g.company.payroll)
      (statute := "Payroll Tax Act 1971 (Qld) mental health levy: 0.25 % of wages above $10 million and a further 0.5 % above $100 million")] else [])

/-- Victorian Emergency Services and Volunteers Fund, 2026-27 (2 Dec 2026). Fire Services Property Levy Act 2012 (Vic)
as amended by the Fire Services Property Amendment (Emergency Services and Volunteers Fund) Act 2025 (No. 16/2025);
rates of the year from the State Revenue Office Victoria page "Emergency Services and Volunteers Fund current rates"
(updated 29 September 2026): fixed charge $139 residential (including vacant residential), $282 non-residential;
variable rate in cents per $1,000 of capital improved value: residential 17.3, commercial 133, industrial 133,
primary production 28.7, public benefit 5.7. Contribution = fixed charge + variable rate x capital improved value.
Returns (fixed charge, variable rate per $1,000,000 of capital improved value). -/
def esvfRate (cls : String) : Int × Int :=
  let c := cls.toLower
  if c == "commercial" || c == "industrial" then (282, 1330)
  else if c == "primaryproduction" || c == "primary production" then (282, 287)
  else if c == "publicbenefit" || c == "public benefit" then (282, 57)
  else (139, 173)

/-- Read from the asset record: `capitalImprovedValue`, `landUseClass` (residential | commercial | industrial |
primaryProduction | publicBenefit; absent: residential), and optional `pensionerConcessionCard` / `pensionerConcession` /
`dvaGoldCard` (boolean, $50 concession under Fire Services Property Levy Act 2012 (Vic) s. 29 for eligible Pensioner
Concession Card or DVA Gold Card holder on their residential principal place of residence; `ppr` defaults true unless
explicitly false). A Victorian asset without `capitalImprovedValue` gets no line (the levy is on the capital improved
value, which the site value does not give). Whole dollars, half up. -/
def ownEsvf (g : CanonGlobal) : List Charge :=
  let arr := TaxKernel.K.«assets».arr g.raw
  (List.range arr.size).filterMap fun i =>
    let a := arr.getD i Json.null
    let civ := TaxKernel.K.«capitalImprovedValue».int a
    if civ ≤ 0 || assetState g i != "VIC" then none else
    let cls := (TaxKernel.K.«landUseClass».str a).toLower
    let fr := esvfRate cls
    let isRes := cls == "" || cls == "residential"
    let isPpr := match a.getObjValAs? Bool "ppr" with | .ok false => false | _ => true
    let hasConc := isRes && isPpr &&
      (TaxKernel.K.«pensionerConcessionCard».bool a || TaxKernel.K.«pensionerConcession».bool a || TaxKernel.K.«dvaGoldCard».bool a)
    let rawAmt := fr.1 + (civ * fr.2 + 500000) / 1000000 - (if hasConc then 50 else 0)
    let amt := if rawAmt < 0 then 0 else rawAmt
    some (flatCharge .propertyRecurrent "Emergency Services and Volunteers Fund (VIC)" amt
      (event := s!"asset {i + 1}") (level := .state) (base := civ)
      (statute := "Fire Services Property Levy Act 2012 (Vic) as amended by Act No. 16/2025; 2026-27 rates (State Revenue Office): fixed charge $139 residential / $282 non-residential plus cents per $1,000 of capital improved value: residential 17.3, commercial and industrial 133, primary production 28.7, public benefit 5.7" ++ (if hasConc then "; s. 29: less $50 pensioner concession on residential PPR" else "")))

/-- NSW payroll tax of a group member or of an employer with interstate wages (2 Dec 2026). Payroll Tax Act 2007 (NSW)
Part 5 and Sch. 1, as Revenue NSW states the rule ("What is payroll tax grouping?", calculating group liability,
rates from 1 July 2026: 5.45 % and $1,200,000): only one member of a group claims the threshold, the designated group
employer; its threshold is (group NSW wages / group Australian wages) x $1,200,000; every other member pays 5.45 % on
all its NSW wages. Worked example of that page: NSW wages 500,000 and 100,000, interstate wages 800,000 and 600,000:
threshold 360,000, designated employer (500,000 - 360,000) x 5.45 % = 7,630, the other member 100,000 x 5.45 % = 5,450.
Company keys: `payrollGroupWages` (Australian taxable wages of the other group members), `payrollGroupNswWages` (their
NSW wages; absent: all of them), `payrollInterstateWages` (this employer's own wages outside NSW; `company.payroll`
stays its NSW wages), `payrollGroupDesignated` (false: this employer is not the designated group employer and has no
threshold). None of the keys: nothing changes. The Act's text on legislation.nsw.gov.au could not be read (the host
refuses); the rule is taken from the administrator's page. -/
def groupPayroll (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if g.entity != .company || other (companyState g) then [] else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
  let hasK (k : String) : Bool := match co.getObjVal? k with | .ok _ => true | _ => false
  if !(hasK "payrollGroupWages" || hasK "payrollGroupNswWages" || hasK "payrollInterstateWages" || hasK "payrollGroupDesignated") then [] else
  match prev.find? (fun c => c.oecd == .payroll && contains c.tax "NSW") with
  | none => []
  | some c0 =>
    let own := pos g.company.payroll
    let ownOut := pos (TaxKernel.K.«payrollInterstateWages».int co)
    let grpAus := pos (TaxKernel.K.«payrollGroupWages».int co)
    let grpNsw := if hasK "payrollGroupNswWages" then min grpAus (pos (TaxKernel.K.«payrollGroupNswWages».int co)) else grpAus
    let designated : Bool := match co.getObjVal? TaxKernel.K.«payrollGroupDesignated».name with | .ok (Json.bool false) => false | _ => true
    let aus := own + ownOut + grpAus
    let thr : Int := if !designated || aus ≤ 0 then 0 else 1200000 * (own + grpNsw) / aus
    let due := 545 * pos (own - thr) / 10000
    if due == c0.due then [] else
    [flatCharge .payroll "Payroll tax (NSW): one threshold for the group, apportioned by NSW wages" (due - c0.due)
      (level := .state) (bearer := .entity) (base := own)
      (statute := s!"Payroll Tax Act 2007 (NSW) Part 5, Sch. 1: threshold {thr} = $1,200,000 x group NSW wages {own + grpNsw} / group Australian wages {aus} (nil for a member that is not the designated group employer); 5.45 % of the NSW wages above it")]

/-- Employer state payroll tax on household employee wages for tax year 2026 (FY 2025-26).
State payroll tax is imposed on the employer on all taxable wages paid or payable to employees,
including mandatory employer superannuation guarantee contributions (12 % from 1 July 2025 up to
the quarterly maximum contribution base of $62,500, i.e. $250,000 a year, maximum $30,000 super;
Superannuation Guarantee (Administration) Act 1992 (Cth) ss. 15(5)-(6), 19(2) Table item 13, 19(4);
ITAA 1997 s. 291-20 concessional cap $30,000 for FY 2025-26):
* NSW (default when no State is stated, or `region` = NSW): Payroll Tax Act 2007 (NSW) ss. 6, 7, 8,
  13(1), 17(1)-(2), Sch. 1 cl. 1: 5.45 % on taxable wages (including superannuation) where the
  employer's annual taxable wages exceed $1,200,000 (FY 2025-26; Revenue NSW thresholds and rates).
* VIC (`region` = VIC): Payroll Tax Act 2007 (Vic) ss. 17(1)-(2), Sch. 1 cl. 1: ordinary rate 4.85 %
  on taxable wages (including superannuation) where the employer's annual taxable wages exceed
  $1,000,000 in FY 2025-26 (regional 1.2125 % rate and >$10M surcharges not modelled for households).
* TAS (`region` = TAS): Payroll Tax Act 2008 (Tas) s. 17(1)-(2): 4.00 % on taxable wages above
  $1,250,000 up to $2,000,000, and 6.10 % above $2,000,000 (superannuation included).
When `employerPayroll` is absent (-1), the employer is treated as above the annual threshold (the
benchmark employer in OECD Taxing Wages). When `employerPayroll` is given and at or below the
State's annual threshold, no payroll tax is charged. Whole-dollar down-rounding matches `Social.lean`. -/
def ownHouseholdPayroll (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .household then [] else
  let s := lineState g
  let st := if s == "" then "NSW" else s
  if st != "NSW" && st != "VIC" && st != "TAS" then [] else
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    if a.wages ≤ 0 then none else
    let emp := employerOf g i
    let taxableHundredths : Int := 100 * a.wages + 12 * min a.wages 250000
    let base : Int := divR .down taxableHundredths 100
    let (bp, cite) : Int × String :=
      if st == "NSW" then
        if emp.payroll ≥ 0 && emp.payroll ≤ 1200000 then (0, "")
        else (545, "Payroll Tax Act 2007 (NSW) ss. 6, 7, 8, 13(1), 17(1)-(2), Sch. 1 cl. 1 (5.45 % above $1,200,000 threshold, FY 2025-26); Superannuation Guarantee (Administration) Act 1992 (Cth) ss. 15(5), 19(2) item 13, 19(4) (12 % SG capped at $250,000/yr)")
      else if st == "VIC" then
        if emp.payroll ≥ 0 && emp.payroll ≤ 1000000 then (0, "")
        else (485, "Payroll Tax Act 2007 (Vic) ss. 17(1)-(2), Sch. 1 cl. 1 (4.85 % above $1,000,000 threshold, FY 2025-26); Superannuation Guarantee (Administration) Act 1992 (Cth) ss. 15(5), 19(2) item 13, 19(4) (12 % SG capped at $250,000/yr)")
      else -- TAS
        if emp.payroll ≥ 0 && emp.payroll ≤ 1250000 then (0, "")
        else if emp.payroll > 1250000 && emp.payroll ≤ 2000000 then
          (400, "Payroll Tax Act 2008 (Tas) s. 17(1)-(2) (4.00 % on $1,250,001-$2,000,000, FY 2025-26); Superannuation Guarantee (Administration) Act 1992 (Cth) ss. 15(5), 19(2) item 13, 19(4) (12 % SG capped at $250,000/yr)")
        else
          (610, "Payroll Tax Act 2008 (Tas) s. 17(1)-(2) (6.10 % above $2,000,000, FY 2025-26); Superannuation Guarantee (Administration) Act 1992 (Cth) ss. 15(5), 19(2) item 13, 19(4) (12 % SG capped at $250,000/yr)")
    if bp ≤ 0 then none else
    let due := divR .down (bp * taxableHundredths) 1000000
    if due ≤ 0 then none else
    some (flatCharge .payroll s!"Payroll tax ({st}, employer)" due
      (event := s!"adult {i + 1} wages") (level := .state) (bearer := .employer)
      (base := base) (statute := cite))

def charges (_args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let out := (prev.filter (outOfNsw g)).filter (·.due != 0)
  out.map (fun c => flatCharge c.oecd c.tax (-c.due) (event := c.event) (level := c.level) (bearer := c.bearer)
      (statute := "the item is in another State or Territory (input region): a NSW Act (Duties Act 1997, Land Tax Act 1956, Payroll Tax Act 2007) charges only land, vehicles and wages in NSW, so the NSW charge does not apply"))
  ++ ownDuty g ++ ownVehicleDuty g out ++ ownLandTax g ++ ownPayroll g ++ ownPayrollSaTas g ++ ownInsuranceDuty g ++ ownEsvf g ++ groupPayroll g prev ++ ownHouseholdPayroll g

def family : Family :=
  { name := "4100/4400/5200/3000 State other than NSW", covers := [], run := charges }

def unsupported (g : CanonGlobal) : List String :=
  let purs := (List.range g.purchases.length).filterMap fun i =>
    let p := g.purchases.getD i default
    let s := purState g i
    if !other s then none
    else if (stateDuty g i p s).isNone && (p.kind == .home || p.kind == .realEstate || p.kind == .land) then
      some s!"purchase {i + 1} ({s}): {s} transfer duty not modelled (ACT rates are set by determination, not read); NSW duty removed"
    else if (stateDuty g i p s).isNone then some s!"purchase {i + 1} ({s}): duty on this kind of purchase in {s} not modelled; NSW duty removed"
    else if p.nonResident then some s!"purchase {i + 1} ({s}): foreign-purchaser additional duty of {s} not modelled"
    else none
  let land := if (landIdx g).any (fun i => other (assetState g i)) then
    ["land tax: land outside NSW: VIC (general, trust, absentee owner), TAS (general, foreign investor), QLD (individual, company, absentee) and SA (general, trust) computed on the assets' statutory value (give `assessed` = site/land value; `ownerKind` trust, `foreignOwner`); WA, ACT and NT not modelled; NSW land tax removed (also for any NSW land held together with land elsewhere)"] else []
  let veh := if (List.range g.assets.length).any (fun i => (g.assets.getD i default).kind == .vehicle && other (assetState g i)) then
    ["vehicle registration duty outside NSW: computed for TAS (s. 197) and QLD (s. 383, Sch. 4C; needs cylinders unless electric or hybrid) where the model charged a registration; other States not modelled; NSW duty removed"] else []
  let pay := if g.entity == .company && other (companyState g) && companyState g != "QLD" then
    [s!"payroll tax of {companyState g} not modelled; NSW payroll tax removed"] else []
  purs ++ land ++ veh ++ pay

/-! Guards: hand figures from the statutes -/
-- QLD payroll: $2,000,000: deduction 1,200,000, 4.75 % x 800,000 = 38,000; $3,500,000: 119,428; $10,400,000: 514,800 + levy 1,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard qldPayroll 2000000 == (38000, 0) && qldPayroll 3500000 == (119428, 0) && qldPayroll 10400000 == (514800, 1000)
#guard qldPayroll 1300000 == (0, 0) && qldPayroll 8000000 == (379028, 0)
-- QLD: $10,000 home 100 (s. 91 (3)); $600,000 home 3,500 + (17,325 + 4.5 x 600) - 10,675 = 12,850; general 600,000 = 20,025
#guard qldHome 10000 == 100 && qldGeneral 350000 == 10675 && qldHome 600000 == 12850 && qldGeneral 600000 == 20025
#guard qldGeneral 10000 == 75 && qldFirstHome 600000 == 0 && qldFirstHome 750000 == pos (qldHome 750000 - 8675)
-- VIC: $500,000 PPR 18,370 + 6 % x 60,000 = 21,970; general 2,870 + 6 % x 370,000 = 25,070; FHB $700,000: 37,070 x 2/3 = 24,713
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vicPpr 500000 == 21970 && vicGeneral 500000 == 25070 && vicGeneral 1000000 == 55000 && vicFirstHome 700000 == 24713
-- WA: $500,000 general 11,115 + 4.75 x 1,400 = 17,765; FHO metro $600,000: 13.63 x 1,000 = 13,630
#guard waGeneral 500000 == 17765 && waFirstHome 600000 false false == 13630 && waResidential 150000 == 3012
-- SA: $500,000 21,330; $10,000 100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard saGeneral 500000 == 21330 && saGeneral 10000 == 100
-- TAS: $500 = 50; $500,000 12,935 + 4.25 x 1,250 = 18,247.50 → 18,248
#guard tasGeneral 500 == 50 && tasGeneral 500000 == 18248
-- NT: $500,000: V = 500: 0.06571441 x 250000 + 7500 = 23,928.60 → 23,929; $600,000 4.95 % = 29,700
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ntGeneral 500000 == 23929 && ntGeneral 600000 == 29700

private def lineOf (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def qldLine : CanonGlobal := lineOf "{\"id\":\"a\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"a\",\"adults\":[{\"age\":45}]},\"purchases\":[{\"kind\":\"home\",\"price\":10000,\"region\":\"QLD\",\"date\":\"2025-09-15\"}]}"
private def nswLine : CanonGlobal := lineOf "{\"id\":\"a\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"a\",\"adults\":[{\"age\":45}]},\"purchases\":[{\"kind\":\"home\",\"price\":10000,\"date\":\"2025-09-15\"}]}"
private def prevNsw : List Charge := [flatCharge .transactions "Transfer duty (NSW)" 125 (event := "purchase 1") (level := .state)]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] qldLine prevNsw).map (·.due) == [-125, 100]
#guard (charges [] nswLine prevNsw).isEmpty
-- TAS: $500 car 20 (request example); $30,000 car 900; $38,000 car 1,050 + 11 x 30 = 1,380; $50,000 car 2,000
private def car (v : Nat) (extra : String := "") : Json :=
  match Json.parse ("{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"value\":" ++ toString v ++ extra ++ "}") with
  | .ok j => j | .error _ => Json.null
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vehicleDuty "TAS" (car 500)).map (·.1) == some 20 && (vehicleDuty "TAS" (car 30000)).map (·.1) == some 900
#guard (vehicleDuty "TAS" (car 38000)).map (·.1) == some 1380 && (vehicleDuty "TAS" (car 50000)).map (·.1) == some 2000
-- VIC land: $250,000 -> 975; $800,000 -> 2,250 + 1,200 = 3,450; $2,000,000 -> 11,850 + 3,300 = 15,150
#guard vicLandTax 250000 == 975 && vicLandTax 800000 == 3450 && vicLandTax 2000000 == 15150 && vicLandTax 40000 == 0
-- TAS land: $300,000 -> 50 + 787.50 = 837; $600,000 -> 1,737.50 + 1,500 = 3,237
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tasLandTax 300000 == 837 && tasLandTax 600000 == 3237 && tasLandTax 100000 == 0
-- QLD: $30,000, 4 cylinders: 900; $120,000, 6 cylinders: (3.50 + 2) x 1,200 = 6,600; electric $50,000: 1,000; no cylinders: none
#guard (vehicleDuty "QLD" (car 30000 ",\"cylinders\":4")).map (·.1) == some 900
#guard (vehicleDuty "QLD" (car 120000 ",\"cylinders\":6")).map (·.1) == some 6600
#guard (vehicleDuty "QLD" (car 50000 ",\"fuel\":\"electric\"")).map (·.1) == some 1000 && (vehicleDuty "QLD" (car 30000)).isNone
-- WA first home from 7 May 2026: $600,000 home nil; $700,000 16.15 x 1,000 = 16,150; land $500,000 20.14 x 500 = 10,070
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard waFirstHome26 600000 false == 0 && waFirstHome26 700000 false == 16150 && waFirstHome26 500000 true == 10070
#guard waFirstHome26 450000 true == 0 && waFirstHome26 800001 false == waGeneral 800001
private def purLine (ps : String) : CanonGlobal :=
  lineOf ("{\"id\":\"a\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"a\",\"adults\":[{\"age\":40}]},\"purchases\":[" ++ ps ++ "]}")
private def half (st fh : String) : String :=
  "{\"kind\":\"home\",\"price\":400000,\"region\":\"" ++ st ++ "\",\"date\":\"2026-09-01\",\"arrangement\":\"a\"" ++ fh ++ "}"
-- a 600,000 first home in WA on 1.9.2026: nil (13,630 on the 2025 rates, still used before 7 May 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ownDuty (purLine "{\"kind\":\"home\",\"price\":600000,\"region\":\"WA\",\"date\":\"2026-09-01\",\"firstHome\":true}")).map (·.due) == [0]
#guard (ownDuty (purLine "{\"kind\":\"home\",\"price\":600000,\"region\":\"WA\",\"date\":\"2026-05-06\",\"firstHome\":true}")).map (·.due) == [13630]
-- two halves of one home in one arrangement: WA 800,000 general 32,316 (not 2 x 13,015); QLD first home 21,850
-- (s. 91 on 800,000, no Sch. 4A amount; not 0 + 0); VIC first home 43,070 (s. 28 on 800,000; not 0 + 0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ownDuty (purLine (half "WA" "" ++ "," ++ half "WA" ""))).map (·.due) == [32316]
#guard (ownDuty (purLine (half "QLD" ",\"firstHome\":true" ++ "," ++ half "QLD" ",\"firstHome\":true"))).map (·.due) == [21850]
#guard (ownDuty (purLine (half "VIC" ",\"firstHome\":true" ++ "," ++ half "VIC" ",\"firstHome\":true"))).map (·.due) == [43070]

-- Employer state payroll tax on household wages (FY 2025-26 / key 2026): NSW 5.45 %, VIC 4.85 %, TAS 4.00 % / 6.10 %, 12 % SG capped at $250,000
private def wageLine (w : Nat) (extraAdult : String := "") (extraTop : String := "") (yr : Nat := 2026) : CanonGlobal :=
  lineOf ("{\"id\":\"w\",\"year\":" ++ toString yr ++ ",\"schema\":\"global/2.0\"" ++ extraTop ++
    ",\"household\":{\"id\":\"w\",\"adults\":[{\"age\":35,\"wages\":" ++ toString w ++ extraAdult ++ "}]}}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ownHouseholdPayroll (wageLine 54337)).map (·.due) == [3316]
#guard (ownHouseholdPayroll (wageLine 108674)).map (·.due) == [6633]
#guard (ownHouseholdPayroll (wageLine 217348)).map (·.due) == [13266]
#guard (ownHouseholdPayroll (wageLine 543370)).map (·.due) == [31248]
#guard (ownHouseholdPayroll (wageLine 108674 ",\"employerPayroll\":1000000")).isEmpty
#guard (ownHouseholdPayroll (wageLine 108674 "" ",\"region\":\"VIC\"")).map (·.due) == [5903]
#guard (ownHouseholdPayroll (wageLine 108674 ",\"employerPayroll\":1000000" ",\"region\":\"VIC\"")).isEmpty
#guard (ownHouseholdPayroll (wageLine 108674 "" ",\"region\":\"TAS\"")).map (·.due) == [7424]
#guard (ownHouseholdPayroll (wageLine 108674 ",\"employerPayroll\":1500000" ",\"region\":\"TAS\"")).map (·.due) == [4868]
#guard (ownHouseholdPayroll (wageLine 108674 "" "" 2025)).isEmpty

end AuGlobal.Y2026.States

-- B5 statute tests: begin (dollars; expected values by arithmetic from the anchored rate tables (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (Land Tax Act 2010 (Qld) Sch. 1 (individuals): nil below $600,000; $500 plus 1 cent for each $1 over $600,000; $4,500 plus 1.65 cents over $1,000,000; $37,500 plus 1.25 cents over $3,000,000; $62,500 plus 1.75 cents over $5,000,000; $150,000 plus 2.25 cents over $10,000,000, via anchor anchor_AuGlobal_Y2026_States_qldLandInd): QLD land of an individual valued 599,999 / 600,000 / 1,000,000 / 3,000,000 / 5,000,000 / 12,000,000
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, assets := [{ kind := .land, value := 599999 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == []
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, assets := [{ kind := .land, value := 600000 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == [500]
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, assets := [{ kind := .land, value := 1000000 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == [4500]
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, assets := [{ kind := .land, value := 3000000 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == [37500]
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, assets := [{ kind := .land, value := 5000000 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == [62500]
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, assets := [{ kind := .land, value := 12000000 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == [195000]
-- provenance: statute (Land Tax Act 2010 (Qld) Sch. 2 (companies and trustees): nil below $350,000; $1,450 plus 1.7 cents for each $1 over $350,000; $33,750 plus 1.5 cents over $2,250,000; $75,000 plus 2.25 cents over $5,000,000; $187,500 plus 2.75 cents over $10,000,000, via anchor anchor_AuGlobal_Y2026_States_qldLandCo): QLD land of a company valued 349,999 / 350,000 / 2,250,000 / 6,000,000 / 12,000,000
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, entity := .company, assets := [{ kind := .land, value := 349999 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == []
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, entity := .company, assets := [{ kind := .land, value := 350000 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == [1450]
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, entity := .company, assets := [{ kind := .land, value := 2250000 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == [33750]
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, entity := .company, assets := [{ kind := .land, value := 6000000 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == [97500]
#guard (AuGlobal.Y2026.States.ownLandTax { id := "q", year := 2026, household := default, entity := .company, assets := [{ kind := .land, value := 12000000 }], raw := Lean.Json.mkObj [("region", Lean.Json.str "QLD")] }).map (·.due) == [242500]
-- B5 statute tests: end

-- B8 statute tests: begin
/- B8 (wrong-number detection): Duties Act 2001 (Qld) Schedule 3 (law/qld_duties2001_whole_20261211.txt): nil to $5,000;
$1.50 for each $100, or part of $100, over $5,000; $1,050 + $3.50 over $75,000; $17,325 + $4.50 over $540,000; $38,025 +
$5.75 over $1m. At each threshold and one dollar above (one more $100 part; whole dollars, half up as the model reports):
5,000 -> 0; 5,001 -> 1.50 -> 2; 75,000 -> 1,050; 75,001 -> 1,053.50 -> 1,054; 540,000 -> 17,325; 540,001 -> 17,329.50 ->
17,330; 1,000,000 -> 38,025; 1,000,001 -> 38,030.75 -> 38,031; 600,000 -> 17,325 + 600 x 4.50 = 20,025. -/
-- provenance: statute (Duties Act 2001 (Qld) Schedule 3, law/qld_duties2001_whole_20261211.txt)
#guard [5000, 5001, 75000, 75001, 540000, 540001, 1000000, 1000001, 600000].map AuGlobal.Y2026.States.qldGeneral == [0, 2, 1050, 1054, 17325, 17330, 38025, 38031, 20025]
/- Duties Act 2000 (Vic) (law/vic_duties2000_v141_auth_20261211.txt) s. 28 (1) general rates (1.4 %; $350 + 2.4 % over
$25,000; $2,870 + 6 % over $130,000; 5.5 % of the value from $960,000; $110,000 + 6.5 % over $2m) and s. 57J PPR table
($2,870 + 5 % over $130,000; $18,370 + 6 % over $440,000, to $550,000), rounded to the whole dollar, fifty cents down:
25,000 -> 350; 130,000 -> 2,870; 500,000 -> 25,070; 960,000 -> 52,670; 1,000,000 -> 55,000; 2,500,000 -> 142,500; PPR
300,000 -> 11,370; 130,011 -> 2,870.55 -> 2,871; 440,000 -> 18,370; 500,000 -> 21,970; 550,000 -> 24,970. -/
-- provenance: statute (Duties Act 2000 (Vic) ss. 28 (1), 57J, law/vic_duties2000_v141_auth_20261211.txt)
#guard [25000, 130000, 500000, 960000, 1000000, 2500000].map AuGlobal.Y2026.States.vicGeneral == [350, 2870, 25070, 52670, 55000, 142500]
#guard [300000, 130011, 440000, 500000, 550000].map AuGlobal.Y2026.States.vicPpr == [11370, 2871, 18370, 21970, 24970]
-- B8 statute tests: end
