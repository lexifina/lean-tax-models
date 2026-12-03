import AuGlobal.Y2026.Duty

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
  let cands := [strField g.raw "region", strField g.household.raw "region", strField g.raw "state",
    strField g.household.raw "state"]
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

def rawPur (g : CanonGlobal) (i : Nat) : Json := (arrField g.raw "purchases").getD i Json.null

/-- Duty and statute for purchase `i` in State `s`; `none` when not modelled. -/
def stateDuty (g : CanonGlobal) (i : Nat) (p : Purchase) (s : String) : Option (Int × String) :=
  let v := p.price
  let home := p.kind == .home
  let land := p.kind == .land
  let newHome := boolField (rawPur g i) "newHome"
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
    else if home && boolField (rawPur g i) "pensionerConcessionCard" then some (vicFirstHome v, "Duties Act 2000 (Vic) s. 60 (1)-(3), s. 60AA: eligible pensioner exemption to $600,000, concession to $750,000 (duty x (A - 600 000) / 150 000)")
    else if home then some (vicPpr v, "Duties Act 2000 (Vic) s. 57J PPR concession to $550,000, s. 28 general rate above")
    else some (vicGeneral v, "Duties Act 2000 (Vic) s. 28 (1) general rate")
  | "WA" =>
    let outside := boolField (rawPur g i) "waOutsideMetro"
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

def assetJ (g : CanonGlobal) (n : Nat) : Json := (arrField g.raw "assets").getD (n - 1) Json.null

def vehicleDuty (s : String) (a : Json) : Option (Int × String) :=
  let v := pos (intField a "value")
  let kind := (strField a "vehicleKind").toLower
  let fuel := (strField a "fuel").toLower
  let heavy := intField a "gvmKg" > 4500 || intField a "massKg" > 4500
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
  | "QLD" =>
    let cyl := intField a "cylinders"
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
        (statute := st) (base := pos (intField (assetJ g n) "value"))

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

def ownLandTax (g : CanonGlobal) : List Charge :=
  let valueIn := fun (s : String) => isum (((landIdx g).filter (fun i => assetState g i == s)).map
    (fun i => (g.assets.getD i default).statutoryValue))
  let vic := valueIn "VIC"
  let tas := valueIn "TAS"
  (if vic > 0 then [flatCharge .propertyRecurrent "Land tax (VIC)" (vicLandTax vic) (level := .state) (base := vic)
      (statute := "Land Tax Act 2005 (Vic) s. 35, Sch. 1 Part 1 cl. 1.6 Table 1.6 (2024-2033 general rates)")] else [])
  ++ (if tas > 0 then [flatCharge .propertyRecurrent "Land tax (TAS)" (tasLandTax tas) (level := .state) (base := tas)
      (statute := "Land Tax Rating Act 2000 (Tas) s. 6, Sch. 1 (from 1 July 2024)")] else [])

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

/-- Read from the asset record: `capitalImprovedValue` and `landUseClass` (residential | commercial | industrial |
primaryProduction | publicBenefit; absent: residential). A Victorian asset without `capitalImprovedValue` gets no
line (the levy is on the capital improved value, which the site value does not give). No concession, rebate or single
farm enterprise exemption is applied. Whole dollars, half up. -/
def ownEsvf (g : CanonGlobal) : List Charge :=
  let arr := arrField g.raw "assets"
  (List.range arr.size).filterMap fun i =>
    let a := arr.getD i Json.null
    let civ := intField a "capitalImprovedValue"
    if civ ≤ 0 || assetState g i != "VIC" then none else
    let fr := esvfRate (strField a "landUseClass")
    some (flatCharge .propertyRecurrent "Emergency Services and Volunteers Fund (VIC)" (fr.1 + (civ * fr.2 + 500000) / 1000000)
      (event := s!"asset {i + 1}") (level := .state) (base := civ)
      (statute := "Fire Services Property Levy Act 2012 (Vic) as amended by Act No. 16/2025; 2026-27 rates (State Revenue Office): fixed charge $139 residential / $282 non-residential plus cents per $1,000 of capital improved value: residential 17.3, commercial and industrial 133, primary production 28.7, public benefit 5.7"))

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
  let co := match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null
  let hasK (k : String) : Bool := match co.getObjVal? k with | .ok _ => true | _ => false
  if !(hasK "payrollGroupWages" || hasK "payrollGroupNswWages" || hasK "payrollInterstateWages" || hasK "payrollGroupDesignated") then [] else
  match prev.find? (fun c => c.oecd == .payroll && contains c.tax "NSW") with
  | none => []
  | some c0 =>
    let own := pos g.company.payroll
    let ownOut := pos (intField co "payrollInterstateWages")
    let grpAus := pos (intField co "payrollGroupWages")
    let grpNsw := if hasK "payrollGroupNswWages" then min grpAus (pos (intField co "payrollGroupNswWages")) else grpAus
    let designated : Bool := match co.getObjVal? "payrollGroupDesignated" with | .ok (Json.bool false) => false | _ => true
    let aus := own + ownOut + grpAus
    let thr : Int := if !designated || aus ≤ 0 then 0 else 1200000 * (own + grpNsw) / aus
    let due := 545 * pos (own - thr) / 10000
    if due == c0.due then [] else
    [flatCharge .payroll "Payroll tax (NSW): one threshold for the group, apportioned by NSW wages" (due - c0.due)
      (level := .state) (bearer := .entity) (base := own)
      (statute := s!"Payroll Tax Act 2007 (NSW) Part 5, Sch. 1: threshold {thr} = $1,200,000 x group NSW wages {own + grpNsw} / group Australian wages {aus} (nil for a member that is not the designated group employer); 5.45 % of the NSW wages above it")]

def charges (_args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let out := (prev.filter (outOfNsw g)).filter (·.due != 0)
  out.map (fun c => flatCharge c.oecd c.tax (-c.due) (event := c.event) (level := c.level) (bearer := c.bearer)
      (statute := "the item is in another State or Territory (input region): a NSW Act (Duties Act 1997, Land Tax Act 1956, Payroll Tax Act 2007) charges only land, vehicles and wages in NSW, so the NSW charge does not apply"))
  ++ ownDuty g ++ ownVehicleDuty g out ++ ownLandTax g ++ ownPayroll g ++ ownEsvf g ++ groupPayroll g prev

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
    ["land tax: land outside NSW: VIC (Table 1.6) and TAS (Sch. 1) general rates computed on the assets' statutory value (give `assessed` = site/land value); other States not modelled; NSW land tax removed (also for any NSW land held together with land elsewhere)"] else []
  let veh := if (List.range g.assets.length).any (fun i => (g.assets.getD i default).kind == .vehicle && other (assetState g i)) then
    ["vehicle registration duty outside NSW: computed for TAS (s. 197) and QLD (s. 383, Sch. 4C; needs cylinders unless electric or hybrid) where the model charged a registration; other States not modelled; NSW duty removed"] else []
  let pay := if g.entity == .company && other (companyState g) && companyState g != "QLD" then
    [s!"payroll tax of {companyState g} not modelled; NSW payroll tax removed"] else []
  purs ++ land ++ veh ++ pay

/-! Guards: hand figures from the statutes -/
-- QLD payroll: $2,000,000: deduction 1,200,000, 4.75 % x 800,000 = 38,000; $3,500,000: 119,428; $10,400,000: 514,800 + levy 1,000
#guard qldPayroll 2000000 == (38000, 0) && qldPayroll 3500000 == (119428, 0) && qldPayroll 10400000 == (514800, 1000)
#guard qldPayroll 1300000 == (0, 0) && qldPayroll 8000000 == (379028, 0)
-- QLD: $10,000 home 100 (s. 91 (3)); $600,000 home 3,500 + (17,325 + 4.5 x 600) - 10,675 = 12,850; general 600,000 = 20,025
#guard qldHome 10000 == 100 && qldGeneral 350000 == 10675 && qldHome 600000 == 12850 && qldGeneral 600000 == 20025
#guard qldGeneral 10000 == 75 && qldFirstHome 600000 == 0 && qldFirstHome 750000 == pos (qldHome 750000 - 8675)
-- VIC: $500,000 PPR 18,370 + 6 % x 60,000 = 21,970; general 2,870 + 6 % x 370,000 = 25,070; FHB $700,000: 37,070 x 2/3 = 24,713
#guard vicPpr 500000 == 21970 && vicGeneral 500000 == 25070 && vicGeneral 1000000 == 55000 && vicFirstHome 700000 == 24713
-- WA: $500,000 general 11,115 + 4.75 x 1,400 = 17,765; FHO metro $600,000: 13.63 x 1,000 = 13,630
#guard waGeneral 500000 == 17765 && waFirstHome 600000 false false == 13630 && waResidential 150000 == 3012
-- SA: $500,000 21,330; $10,000 100
#guard saGeneral 500000 == 21330 && saGeneral 10000 == 100
-- TAS: $500 = 50; $500,000 12,935 + 4.25 x 1,250 = 18,247.50 → 18,248
#guard tasGeneral 500 == 50 && tasGeneral 500000 == 18248
-- NT: $500,000: V = 500: 0.06571441 x 250000 + 7500 = 23,928.60 → 23,929; $600,000 4.95 % = 29,700
#guard ntGeneral 500000 == 23929 && ntGeneral 600000 == 29700

private def lineOf (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def qldLine : CanonGlobal := lineOf "{\"id\":\"a\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"a\",\"adults\":[{\"age\":45}]},\"purchases\":[{\"kind\":\"home\",\"price\":10000,\"region\":\"QLD\",\"date\":\"2025-09-15\"}]}"
private def nswLine : CanonGlobal := lineOf "{\"id\":\"a\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"a\",\"adults\":[{\"age\":45}]},\"purchases\":[{\"kind\":\"home\",\"price\":10000,\"date\":\"2025-09-15\"}]}"
private def prevNsw : List Charge := [flatCharge .transactions "Transfer duty (NSW)" 125 (event := "purchase 1") (level := .state)]
#guard (charges [] qldLine prevNsw).map (·.due) == [-125, 100]
#guard (charges [] nswLine prevNsw).isEmpty
-- TAS: $500 car 20 (request example); $30,000 car 900; $38,000 car 1,050 + 11 x 30 = 1,380; $50,000 car 2,000
private def car (v : Nat) (extra : String := "") : Json :=
  match Json.parse ("{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"value\":" ++ toString v ++ extra ++ "}") with
  | .ok j => j | .error _ => Json.null
#guard (vehicleDuty "TAS" (car 500)).map (·.1) == some 20 && (vehicleDuty "TAS" (car 30000)).map (·.1) == some 900
#guard (vehicleDuty "TAS" (car 38000)).map (·.1) == some 1380 && (vehicleDuty "TAS" (car 50000)).map (·.1) == some 2000
-- VIC land: $250,000 -> 975; $800,000 -> 2,250 + 1,200 = 3,450; $2,000,000 -> 11,850 + 3,300 = 15,150
#guard vicLandTax 250000 == 975 && vicLandTax 800000 == 3450 && vicLandTax 2000000 == 15150 && vicLandTax 40000 == 0
-- TAS land: $300,000 -> 50 + 787.50 = 837; $600,000 -> 1,737.50 + 1,500 = 3,237
#guard tasLandTax 300000 == 837 && tasLandTax 600000 == 3237 && tasLandTax 100000 == 0
-- QLD: $30,000, 4 cylinders: 900; $120,000, 6 cylinders: (3.50 + 2) x 1,200 = 6,600; electric $50,000: 1,000; no cylinders: none
#guard (vehicleDuty "QLD" (car 30000 ",\"cylinders\":4")).map (·.1) == some 900
#guard (vehicleDuty "QLD" (car 120000 ",\"cylinders\":6")).map (·.1) == some 6600
#guard (vehicleDuty "QLD" (car 50000 ",\"fuel\":\"electric\"")).map (·.1) == some 1000 && (vehicleDuty "QLD" (car 30000)).isNone
-- WA first home from 7 May 2026: $600,000 home nil; $700,000 16.15 x 1,000 = 16,150; land $500,000 20.14 x 500 = 10,070
#guard waFirstHome26 600000 false == 0 && waFirstHome26 700000 false == 16150 && waFirstHome26 500000 true == 10070
#guard waFirstHome26 450000 true == 0 && waFirstHome26 800001 false == waGeneral 800001
private def purLine (ps : String) : CanonGlobal :=
  lineOf ("{\"id\":\"a\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"a\",\"adults\":[{\"age\":40}]},\"purchases\":[" ++ ps ++ "]}")
private def half (st fh : String) : String :=
  "{\"kind\":\"home\",\"price\":400000,\"region\":\"" ++ st ++ "\",\"date\":\"2026-09-01\",\"arrangement\":\"a\"" ++ fh ++ "}"
-- a 600,000 first home in WA on 1.9.2026: nil (13,630 on the 2025 rates, still used before 7 May 2026)
#guard (ownDuty (purLine "{\"kind\":\"home\",\"price\":600000,\"region\":\"WA\",\"date\":\"2026-09-01\",\"firstHome\":true}")).map (·.due) == [0]
#guard (ownDuty (purLine "{\"kind\":\"home\",\"price\":600000,\"region\":\"WA\",\"date\":\"2026-05-06\",\"firstHome\":true}")).map (·.due) == [13630]
-- two halves of one home in one arrangement: WA 800,000 general 32,316 (not 2 x 13,015); QLD first home 21,850
-- (s. 91 on 800,000, no Sch. 4A amount; not 0 + 0); VIC first home 43,070 (s. 28 on 800,000; not 0 + 0)
#guard (ownDuty (purLine (half "WA" "" ++ "," ++ half "WA" ""))).map (·.due) == [32316]
#guard (ownDuty (purLine (half "QLD" ",\"firstHome\":true" ++ "," ++ half "QLD" ",\"firstHome\":true"))).map (·.due) == [21850]
#guard (ownDuty (purLine (half "VIC" ",\"firstHome\":true" ++ "," ++ half "VIC" ",\"firstHome\":true"))).map (·.due) == [43070]

end AuGlobal.Y2026.States
