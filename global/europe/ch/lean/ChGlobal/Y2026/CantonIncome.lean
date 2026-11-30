import ChGlobal.Model
import ChGlobal.Y2026.PitLine

/-!
# Switzerland 2026: ordinary cantonal and communal income tax of BE, AG, SG, BS, TG, SO, GR (opusA3, 30 Nov 2026)

Same pattern as Lucerne in `ChGlobal.Y2026.Cantons` (opusB): wages less the employee's AHV/IV/EO, ALV, NBU and BVG
contributions (the model's own 2026 social computation), less the canton's flat-rate Berufskosten (travel and meals not
claimed, as for Zürich and Lucerne); less the insurance-premium deduction at its maximum, the second-earner deduction,
pillar 3a (`pensionContributions`, at most 7,258 per earner); less the canton's social deductions; taxable income
rounded down to 100; the simple tax by the canton's tariff (married couples and single parents: the canton's joint
tariff or the rate of the income divided by its divisor); times the 2026 multipliers of the canton and of the cantonal
capital (the default commune; another `municipality` is noted, not priced). Church tax not modelled.

Figures: the cantonal acts (held texts in `othertax/wo1/sources/ch_statutes/<CC>/`), with the
amounts indexed for 2026 as the Federal Tax Administration publishes them for the tax year 2026 (ESTV published scales,
deductions and multipliers 2026:,
).

- **BE** StG BE (BSG 661.11, Stand 1.1.2026) Art. 31 (Berufskosten flat rate 3 %, 2,000-4,000), Art. 38 (1) g
  (2,450 / 4,900; 3,600 / 7,200 without pillar contributions; +700 per child), Art. 38 (2) (2 % of both spouses' earned
  income, at most 9,500, at most the smaller one), Art. 40 (1) 5,300 per taxpayer, (2) 2,400 single household,
  (3) a 8,300 per child, c 1,300 per child for single parents, (6)-(7) low-income deduction; Art. 42 tariffs (single;
  married and single parents); multipliers 2026 Kanton 2.975, Stadt Bern 1.54.
- **AG** StG AG (SAR 651.100) § 35 Berufskosten (3 %, 2,000-4,000), § 40 g insurance (3,800 / 7,600 in 2026), h second
  earner 600; § 42 (1) a children 9,300 (to 14), 10,300 (to 18), 12,400 (adult in education); § 43 tariff, (2) rate of
  half the income for married couples and single parents; Steuerfuss 2026 Kanton 103 %, Aarau 96 %.
- **SG** StG SG (sGS 811.1, Stand 1.1.2026) Art. 39 with StV Art. 21 (Berufskosten 700 + 10 % of net wage, at most
  2,400); Art. 45 (1) g insurance 3,400 / 6,800 (3,900 / 7,900 without pillar), +1,100 per child; second earner 500;
  Art. 48 children 7,600 (under 7), 10,800; Art. 50 tariff, above 264,500 8.5 % of the whole, (3)-(4) rate of half the
  income for married couples and single parents; Steuerfuss 2026 Kanton 105 %, Stadt St. Gallen 138 %.
- **BS** StG BS (SG 640.100) § 27 (2) Pauschalbetrag 4,200 (2026), § 32 (1) g insurance 4,200 / 8,400, second earner
  1,100; § 35 (1) a 9,000 per child, c 19,500, d 38,000 married, e 32,600 single parent (2026, § 37 indexation);
  § 36 Tarif A / Tarif B (21 %, 27.25 %, 28.25 %), § 36a 100 % (Basel: canton and city together).
- **TG** StG TG (RB 640.1) Berufskosten 3 % (2,000-4,000), insurance 3,500 / 7,000, +1,000 per child; children
  7,400 (minor), 8,500 (18-19), 10,600 (older); § 37 tariff, (2) divisor 2.0 for married couples and single parents;
  Steuerfuss 2026 Kanton 109 %, Frauenfeld 142 %.
- **SO** StG SO (BGS 614.11) Berufskosten 3 % (2,000-4,000), insurance 2,600 / 5,200 (3,900 / 7,800 without pillar),
  +700 (1,050) per child, second earner 1,000; § 43 (1) a 9,300 per child; § 44 tariff, above 319,900 10.5 % of the
  whole, (2) divisor 1.9 for married couples and single parents; Steuerfuss 2026 Kanton 104 %, Solothurn 112 %.
- **GR** StG GR (BR 720.000) Art. 31 (1) c Berufskosten 10 % (1,400-3,300 in 2026), insurance 4,600 / 9,200
  (5,800 / 11,600 without pillar), +1,000 per child, second earner 2,200; children 9,900 (under 7), 13,700; Art. 39
  tariff, above 780,440 11 % of the whole, (2) divisor 1.9; Steuerfuss 2026 Kanton 92 %, Chur 88 %.

Children under 25 count as minors or in education (as for Lucerne). Not modelled: self-employment, unmarried couples
(two returns), church tax, partial taxation of qualifying dividends, actual premiums below the maximum, travel and
meal costs, childcare costs, wealth in BE's low-income test.
-/

namespace ChGlobal.Y2026.CantonIncome
open TaxKernel TaxKernel.Global Lean

def soloDetail (args : List String) (g : CanonGlobal) (i : Nat) : Json :=
  let a := (arrField g.household.raw "adults").getD i Json.null
  let hh := Json.mkObj [("id", Json.str "solo"), ("year", toJson (2026 : Nat)), ("adults", Json.arr #[a])]
  (ChGlobal.Y2026.pitLine26 args hh).getObjValD "detail"

/-- What every canton below reads from the line. -/
structure Facts where
  married : Bool := false
  earned : List Int := []     -- per adult: wage less employee contributions (0 without wage)
  pillar : Bool := false      -- BVG contributions or pillar 3a paid
  other : Int := 0            -- pensions, interest, dividends, rent
  p3a : Int := 0
  kids : Int := 0             -- children under 25
  u7 : Int := 0
  u14 : Int := 0
  u18 : Int := 0
  u20 : Int := 0
  deriving Inhabited, Repr

def facts (args : List String) (g : CanonGlobal) : Facts :=
  let c := g.household
  let n := c.adults.length
  let per := (List.range n).map fun i =>
    let a := c.adults.getD i default
    if a.wages ≤ 0 then ((0 : Int), (0 : Int)) else
    let d := soloDetail args g i
    let con := divR .halfUp (jInt d "ahvIvEoRp" + jInt d "alvRp" + jInt d "nbuRp") 100 + jInt d "bvgEmployee"
    (pos (a.wages - con), jInt d "bvgEmployee")
  let earners : Int := (per.filter (·.1 > 0)).length
  let p3aIn := pos (intField c.raw "pensionContributions")
  { married := c.married && n == 2,
    earned := per.map (·.1),
    pillar := per.any (·.2 > 0) || p3aIn > 0,
    other := (c.adults.map (·.pension)).foldl (· + ·) 0 + c.interest + c.dividends + c.rentalIncome,
    p3a := min p3aIn (7258 * earners),
    kids := (c.children.filter (·.age < 25)).length,
    u7 := (c.children.filter (·.age < 7)).length,
    u14 := (c.children.filter (·.age < 14)).length,
    u18 := (c.children.filter (·.age < 18)).length,
    u20 := (c.children.filter (·.age < 20)).length }

/-- A canton's rules. Multipliers in percent x 100 (451.5 % = 45150); tariffs in ticks (francs x basis points). -/
structure P where
  cc : String
  place : String
  bfs : String
  units : Int
  bk : Int → Int
  insS : Int
  insM : Int
  insSNo : Int
  insMNo : Int
  insKid : Int
  insKidNo : Int
  second : Int → Int → Int
  social : Facts → Int → Int
  dNum : Int        -- joint rate base = income x dDen / dNum (1 / 1: the canton has its own joint tariff)
  dDen : Int
  tariff : Bool → Int → Int
  statute : String

def clampPct (pctBp lo hi : Int) (net : Int) : Int := max lo (min hi (divR .halfUp (net * pctBp) 10000))

def simpleTicks (p : P) (joint : Bool) (x : Int) : Int :=
  if x ≤ 0 then 0 else
  if joint && p.dNum != p.dDen then
    let rb := x * p.dDen / p.dNum
    if rb ≤ 0 then 0 else p.tariff joint rb * x / rb
  else p.tariff joint x

structure R where
  rein : Int
  taxable : Int
  ticks : Int
  tax : Int
  deriving Repr, Inhabited, BEq

def compute (p : P) (f : Facts) : R :=
  let bks := f.earned.map fun e => if e ≤ 0 then 0 else min e (p.bk e)
  let work := (List.zipWith (· - ·) f.earned bks)
  let eins := work.foldl (· + ·) 0 + f.other
  let ins := (if f.married then (if f.pillar then p.insM else p.insMNo) else (if f.pillar then p.insS else p.insSNo)) +
    f.kids * (if f.pillar then p.insKid else p.insKidNo)
  let second := if f.married then
      (match work with | [e1, e2] => if e1 > 0 && e2 > 0 then min (min e1 e2) (p.second e1 e2) else 0 | _ => 0) else 0
  let rein := pos (eins - ins - second - f.p3a)
  let taxable := toMultiple .down 100 (pos (rein - p.social f rein))
  let ticks := simpleTicks p (f.married || f.kids > 0) taxable
  { rein, taxable, ticks, tax := divR .halfUp (ticks * p.units) 100000000 }

/-! ## Tariffs (2026) -/

def agTicks (b : Int) : Int :=
  (Schedule.ofList [(0, 0), (4300, 100), (8100, 200), (12000, 300), (16200, 400), (20500, 500), (25700, 600),
    (33100, 700), (41700, 800), (51300, 850), (63100, 900), (74800, 950), (110100, 1000), (176400, 1050),
    (352700, 1100)]).ticks b

def sgTicks (b : Int) : Int :=
  if b > 264500 then b * 850 else
  (Schedule.ofList [(0, 0), (11600, 400), (15800, 600), (33800, 800), (60300, 920), (98400, 940)]).ticks b

def bsTicks (joint : Bool) (b : Int) : Int :=
  if joint then (Schedule.ofList [(0, 2100), (424900, 2725), (632500, 2825)]).ticks b
  else (Schedule.ofList [(0, 2100), (212500, 2725), (316300, 2825)]).ticks b

def tgTicks (b : Int) : Int :=
  (Schedule.ofList [(0, 0), (12200, 200), (14600, 300), (16800, 400), (18900, 500), (21000, 600), (36800, 700),
    (84400, 750), (158400, 800)]).ticks b

def soTicks (b : Int) : Int :=
  if b ≥ 319900 then b * 1050 else
  (Schedule.ofList [(0, 0), (12400, 450), (16500, 500), (20600, 650), (23700, 800), (25800, 900), (28900, 950),
    (40200, 1000), (55700, 1050), (101100, 1150)]).ticks b

def grTicks (b : Int) : Int :=
  if b > 780440 then b * 1100 else
  (Schedule.ofList [(0, 0), (16895, 250), (17985, 400), (19075, 500), (20165, 600), (21255, 650), (22345, 700),
    (24525, 800), (31065, 850), (35425, 900), (39785, 950), (44145, 1030), (65945, 1060), (87745, 1070),
    (109545, 1120), (218545, 1130), (327545, 1140), (436545, 1160)]).ticks b

/-! ## Social deductions -/

/-- BE Art. 40 (6)-(7): low-income deduction, reduced per full 2,000 of income above the limit (wealth not read). -/
def beLow (f : Facts) (a : Int) : Int :=
  if f.married then pos (2200 + 600 * f.kids - 300 * (pos (a - 22300) / 2000))
  else pos (1100 + 600 * f.kids - 150 * (pos (a - 16700) / 2000))

def beSocial (f : Facts) (rein : Int) : Int :=
  let base := 5300 * (if f.married then 2 else 1) + (if f.married then 0 else 2400) + 8300 * f.kids +
    (if !f.married then 1300 * f.kids else 0)
  base + beLow f (pos (rein - base))

def bern : P :=
  { cc := "BE", place := "Stadt Bern", bfs := "351", units := 29750 + 15400,
    bk := clampPct 300 2000 4000, insS := 2450, insM := 4900, insSNo := 3600, insMNo := 7200, insKid := 700, insKidNo := 700,
    second := fun e1 e2 => min 9500 (divR .halfUp ((e1 + e2) * 2) 100),
    social := beSocial, dNum := 1, dDen := 1, tariff := ChGlobal.Cover.beIncomeTicks26,
    statute := "StG BE (BSG 661.11) Art. 31, 38 (1) g, 38 (2), 40 (1)-(3), (6)-(7), 42; Steueranlage 2026 Kanton 2.975 + Stadt Bern 1.54" }

def aargau : P :=
  { cc := "AG", place := "Aarau", bfs := "4001", units := 10300 + 9600,
    bk := clampPct 300 2000 4000, insS := 3800, insM := 7600, insSNo := 3800, insMNo := 7600, insKid := 0, insKidNo := 0,
    second := fun _ _ => 600,
    social := fun f _ => 9300 * f.u14 + 10300 * (f.u18 - f.u14) + 12400 * (f.kids - f.u18),
    dNum := 2, dDen := 1, tariff := fun _ b => agTicks b,
    statute := "StG AG (SAR 651.100) §§ 35, 40 g, h, 42 (1) a, 43 (1)-(3) (2026 amounts as published by the ESTV); Steuerfuss 2026 Kanton 103 % + Aarau 96 %" }

def stGallen : P :=
  { cc := "SG", place := "Stadt St. Gallen", bfs := "3203", units := 10500 + 13800,
    bk := fun net => min 2400 (700 + divR .halfUp (net * 10) 100),
    insS := 3400, insM := 6800, insSNo := 3900, insMNo := 7900, insKid := 1100, insKidNo := 1100,
    second := fun _ _ => 500,
    social := fun f _ => 7600 * f.u7 + 10800 * (f.kids - f.u7),
    dNum := 2, dDen := 1, tariff := fun _ b => sgTicks b,
    statute := "StG SG (sGS 811.1) Art. 39 with StV Art. 21, 45 (1) g, 48, 50 (1)-(4); Steuerfuss 2026 Kanton 105 % + Stadt St. Gallen 138 %" }

def basel : P :=
  { cc := "BS", place := "Basel", bfs := "2701", units := 10000,
    bk := fun _ => 4200, insS := 4200, insM := 8400, insSNo := 4200, insMNo := 8400, insKid := 0, insKidNo := 0,
    second := fun _ _ => 1100,
    social := fun f _ => (if f.married then 38000 else if f.kids > 0 then 32600 else 19500) + 9000 * f.kids,
    dNum := 1, dDen := 1, tariff := bsTicks,
    statute := "StG BS (SG 640.100) §§ 27 (2), 32 (1) g, 35 (1) a, c-e, 36 (Tarif A / B), 36a (100 %), 37 (2026 indexed amounts as published by the ESTV)" }

def thurgau : P :=
  { cc := "TG", place := "Frauenfeld", bfs := "4566", units := 10900 + 14200,
    bk := clampPct 300 2000 4000, insS := 3500, insM := 7000, insSNo := 3500, insMNo := 7000, insKid := 1000, insKidNo := 1000,
    second := fun _ _ => 0,
    social := fun f _ => 7400 * f.u18 + 8500 * (f.u20 - f.u18) + 10600 * (f.kids - f.u20),
    dNum := 2, dDen := 1, tariff := fun _ b => tgTicks b,
    statute := "StG TG (RB 640.1) § 37 (1)-(2) (divisor 2.0), Berufskosten, insurance and child deductions 2026 as published by the ESTV; Steuerfuss 2026 Kanton 109 % + Frauenfeld 142 %" }

def solothurn : P :=
  { cc := "SO", place := "Solothurn", bfs := "2601", units := 10400 + 11200,
    bk := clampPct 300 2000 4000, insS := 2600, insM := 5200, insSNo := 3900, insMNo := 7800, insKid := 700, insKidNo := 1050,
    second := fun _ _ => 1000,
    social := fun f _ => 9300 * f.kids,
    dNum := 19, dDen := 10, tariff := fun _ b => soTicks b,
    statute := "StG SO (BGS 614.11) § 43 (1) a, § 44 (1)-(2) (divisor 1.9; 2026 tariff steps as published by the ESTV); Steuerfuss 2026 Kanton 104 % + Solothurn 112 %" }

def graubuenden : P :=
  { cc := "GR", place := "Chur", bfs := "3901", units := 9200 + 8800,
    bk := clampPct 1000 1400 3300, insS := 4600, insM := 9200, insSNo := 5800, insMNo := 11600, insKid := 1000, insKidNo := 1000,
    second := fun _ _ => 2200,
    social := fun f _ => 9900 * f.u7 + 13700 * (f.kids - f.u7),
    dNum := 19, dDen := 10, tariff := fun _ b => grTicks b,
    statute := "StG GR (BR 720.000) Art. 31 (1) c, 39 (1)-(2) (divisor 1.9; 2026 indexed steps and deductions as published by the ESTV); Steuerfuss 2026 Kanton 92 % + Chur 88 %" }

def cantons : List P := [bern, aargau, stGallen, basel, thurgau, solothurn, graubuenden]

def specOf (cc : String) : Option P := cantons.find? (·.cc == cc)

def supported (g : CanonGlobal) : Bool :=
  let c := g.household
  g.entity == .household && c.adults.all (·.selfEmployment == 0) &&
    (c.adults.length == 1 || (c.adults.length == 2 && c.married))

def municipality (g : CanonGlobal) : String :=
  let m := strField g.household.raw "municipality"
  if m != "" then m else strField g.raw "municipality"

/-- The canton's own ordinary cantonal and communal income tax (francs), for the cantons above. `skip`: the line is on
the model's assessed-income route, which already holds the canton's tax. -/
def charges (cc : String) (args : List String) (g : CanonGlobal) (skip : Bool) : List Charge :=
  match specOf cc with
  | none => []
  | some p =>
    if skip || !supported g then [] else
    let r := compute p (facts args g)
    [flatCharge .pit s!"Staats- und Gemeindesteuer {p.cc} (Einkommen, {p.place})" r.tax (level := .local) (base := r.taxable)
      (statute := s!"{p.statute}; Reineinkommen {r.rein}, steuerbares Einkommen {r.taxable}, einfache Steuer {divR .halfUp r.ticks 10000}")]

def note (cc : String) (g : CanonGlobal) : List String :=
  match specOf cc with
  | none => []
  | some p =>
    if !supported g then
      [s!"Canton {cc}: ordinary cantonal and communal income tax computed only for one taxpayer or a married couple without self-employment; not modelled for this line (the Zürich tax is removed)"]
    else
      let m := municipality g
      [s!"Canton {cc} 2026: ordinary cantonal and communal income tax computed for {p.place} (BFS {p.bfs}, the default commune)" ++
        (if m != "" && m != p.bfs then s!"; municipality {m} stated: its own multiplier is not held, {p.place}'s is used" else "") ++
        "; travel, meal and childcare costs not claimed, insurance premiums at the maximum deduction, church tax and qualifying-dividend partial taxation not modelled; children under 25 counted as in education"]
      ++ (if cc == "SG" then ["Canton SG: the separate tax on pension capital benefits (capitalWithdrawal, StG SG Art. 52) is computed for the City of St. Gallen"] else [])

/-! Guards: hand figures (contributions as the model computes them: wages 80,000 -> 9,136; 120,000 -> 12,500). -/
private def fS : Facts := { earned := [70864], pillar := true }
private def fM : Facts := { married := true, earned := [107500, 0], pillar := true, kids := 2, u7 := 1, u14 := 2, u18 := 2, u20 := 2 }

-- BE single: 70,864 - 2,126 - 2,450 = 66,288; - 5,300 - 2,400 = 58,588 -> 58,500; simple 2,338.00 x 4.515 = 10,556
#guard compute bern fS == { rein := 66288, taxable := 58500, ticks := 23380000, tax := 10556 }
-- BE married, 2 children: 107,500 - 3,225 - 6,300 = 97,975; - 10,600 - 16,600 = 70,775 -> 70,700; simple 2,480.65 x 4.515 = 11,200
#guard compute bern fM == { rein := 97975, taxable := 70700, ticks := 24806500, tax := 11200 }
#guard (compute aargau fS).tax == 7269 && (compute aargau fM).tax == 6093
#guard (compute stGallen fS).tax == 9235 && (compute stGallen fM).tax == 8029
#guard (compute basel fS).tax == 9009 && (compute basel fM).tax == 8169
#guard (compute thurgau fS).tax == 8130 && (compute thurgau fM).tax == 7475
#guard (compute solothurn fS).tax == 10268 && (compute solothurn fM).tax == 9231
#guard (compute graubuenden fS).tax == 7283 && (compute graubuenden fM).tax == 4812

end ChGlobal.Y2026.CantonIncome
