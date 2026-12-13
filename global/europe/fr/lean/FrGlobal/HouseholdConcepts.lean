import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Household concepts (`concept-1`): optional statutory inputs shared by the models

Reads the household, adult, child and disposal concept keys registered in `cover/registry/inputs.jsonl` (`by: CXH`).
Each rule names the provision it follows. A line that gives none of the keys is answered by the model unchanged: the
added family books no charge (`family_none`), so every output line is the model's own.

How a rule acts on the taxable part it computes (statute-specific code below the generic part):
* `add f`: the part is income of the kind `f` (an adult's `wages`, `selfEmployment`, `pension`, or a household field):
  the model is run again with it and the difference of every charge it moves is booked;
* `deduct`: the part is deducted from the person's income, income tax only: from the incomes the rule's `against`
  names, in order (by default wages, then self-employment, then pension); with `std := some s` the deduction is
  claimed instead of a standard deduction `s`: the person's deductions with that option are added up and only their
  excess over `s` is deducted, once;
* `flat`, `scale`: a separate tax on the part (a flat rate or a band schedule);
* `spread f n`: n times the income tax on a 1/n share stacked on the person's income (averaging rules);
* `credit`: a credit against income tax (rate × amount, capped; non-refundable unless stated);
* `own f`: the child's own return (a one-person household of the child's age);
* `alias k`: the amount is given to the key the model already reads for this rule.
Disposal rules rewrite a disposal (market value substituted, cost basis from the transferor, removal of a gift to a
charity) and book the difference of every charge.
-/

namespace FrGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
def flag (j : Json) (k : String) : Bool := boolField j k
def str (j : Json) (k : String) : String := strField j k
def arr (j : Json) (k : String) : List Json := (arrField j k).toList
def setI (j : Json) (k : String) (v : Int) : Json := j.setObjVal! k (toJson v)
def addI (j : Json) (k : String) (d : Int) : Json := if d == 0 then j else setI j k (num j k + d)
def bp (x r : Int) : Int := x * r / 10000
def capAt (cap x : Int) : Int := if cap < 0 then x else min cap x
def mapIdx (h : Json) (k : String) (i : Nat) (f : Json → Json) : Json :=
  h.setObjVal! k (Json.arr ((arr h k).zipIdx.map (fun (a, n) => if n == i then f a else a)).toArray)

/-- Tax on `x` by bands `[(lo, rate bp)]` (each rate from its `lo` to the next `lo`). -/
def bandTax : List (Int × Int) → Int → Int
  | [], _ => 0
  | [(lo, r)], x => bp (pos (x - lo)) r
  | (lo, r) :: (hi, r2) :: rest, x => bp (pos (min x hi - lo)) r + bandTax ((hi, r2) :: rest) x

/-- CSSD621-2(2°)-(6°): interpolate the statutory rate exactly, then
round only the contribution (L133-10). Base and PASS are in cents. -/
def frHealthBand (baseCents passCents loPct hiPct loBp hiBp : Int) : Int :=
  let width := passCents * (hiPct - loPct)
  let rateNumerator := loBp * width + (hiBp - loBp) * (100 * baseCents - loPct * passCents)
  divR .halfUp (baseCents * rateNumerator) (1000000 * width)

/-- CSSD621-1/D621-2, decree2024-688 art6: non-agricultural periods from
1January2025. «8,50%» through «trois fois» PASS, «6,5%» above; lower-base
rates «nul», «1,5%», «4%», «6,5%», «7,7%», «8,5%» at the statutory knots. -/
def frHealthAmount (pass baseCents : Int) : Int :=
  let p := pass * 100
  if 100 * baseCents < 20 * p then 0 -- D621-2(1°): «inférieur à20% ...taux est nul».
  else if 100 * baseCents < 40 * p then frHealthBand baseCents p 20 40 0 150
  else if 100 * baseCents < 60 * p then frHealthBand baseCents p 40 60 150 400
  else if 100 * baseCents < 110 * p then frHealthBand baseCents p 60 110 400 650
  else if 100 * baseCents < 200 * p then frHealthBand baseCents p 110 200 650 770
  else if 100 * baseCents < 300 * p then frHealthBand baseCents p 200 300 770 850
  else divR .halfUp (min baseCents (3 * p) * 850 + pos (baseCents - 3 * p) * 650) 1000000

inductive Who where
  | adult | household | child
  deriving BEq, Inhabited

/-- The incomes a deduction is taken from unless the rule says otherwise: wages, then self-employment, then pension. -/
def deductDefault : List String := ["wages", "selfEmployment", "pension"]

inductive Heads where
  /-- 1100 only -/
  | pit
  /-- taxes on income, social contributions and payroll -/
  | income
  /-- every heading -/
  | every
  /-- social contributions and payroll only -/
  | ssc
  deriving BEq, Inhabited

def Heads.sel : Heads → Charge → Bool
  | .pit, c => c.oecd == .pit
  | .income, c => c.oecd == .pit || c.oecd == .incomeOther || c.oecd == .sscEmployee || c.oecd == .sscEmployer
      || c.oecd == .sscSelf || c.oecd == .payroll
  | .every, _ => true
  | .ssc, c => c.oecd == .sscEmployee || c.oecd == .sscEmployer || c.oecd == .sscSelf || c.oecd == .payroll

inductive Act where
  | add (field : TaxKernel.InputKey) (heads : Heads)
  | deduct
  | flat (name : String) (rateBp : Int)
  | scale (name : String) (bands : List (Int × Int)) (multBp : Int)
  | spread (field : TaxKernel.InputKey) (n : Int)
  | credit (name : String) (rateBp : Int) (cap : Int) (refundable : Bool)
  | own (field : TaxKernel.InputKey)
  /-- the child's own return, income tax only -/
  | ownPit (field : TaxKernel.InputKey)
  | alias (key : TaxKernel.InputKey)
  /-- the concept's own value (any JSON) passed to the model's household or person input `field` -/
  | copy (field : TaxKernel.InputKey)
  /-- a couple taxed as two single persons: the first adult with the children and the household's other income,
  the second adult alone -/
  | separate
  /-- a separate levy at a flat rate under heading `o`, borne by `bearer` -/
  | levy (o : Oecd) (bearer : Bearer) (level : Level) (name : String) (rateBp : Int)
  /-- CSSL133-10: social contributions rounded to nearest whole euro,0.50 up. -/
  | levyRounded (o : Oecd) (bearer : Bearer) (level : Level) (name : String) (rateBp : Int)
  | realActivityLevy (pass rateBp : Int)
  | realActivityPension (pass minimumCents : Int) (complementary : Bool)
  | realActivityInsurance (pass minimumBp capPass rateBp : Int)
  | realActivityHealth (pass : Int)
  | realActivityFamily (pass : Int)
  | pensionSocial (rateBp : Int)
  /-- Keep ordinary remuneration, including declared housing, before the CGI83(2°) income-tax inclusion. -/
  | capturePensionWages
  /-- Calculate supplementary-pension payroll on ordinary remuneration and the social inclusion. -/
  | pensionPayroll
  | termination (pass : Int)
  /-- subtract the part from adult 1's `field` (an expense of the parent's business), headings `heads` -/
  | sub (field : TaxKernel.InputKey) (heads : Heads)
  /-- taxed separately at the person's average income-tax rate on the year's other income -/
  | average (name : String)
  deriving Inhabited

/-- L058/L057 (reviewer D4 2026-12-12): a rule's `key` and an act's `field` / `key` are declared input keys (`TaxKernel.K`),
not Strings: a misspelt or undeclared name no longer compiles. Where the JSON name is needed it is `InputKey.name`, read
through this coercion. -/
local instance : Coe TaxKernel.InputKey String := ⟨TaxKernel.InputKey.name⟩

structure Rule where
  key : TaxKernel.InputKey
  /-- Alternative supplied inputs activate the rule once, retaining its fact conditions. -/
  otherKeys : List String := []
  who : Who
  name : String
  statute : String
  /-- the part the acts apply to, from the person's (household's, child's) object; the household object second -/
  taxable : Json → Json → Int
  acts : List Act
  /-- the incomes a `deduct` act reduces, in order, as the statute defines the base the deduction is taken from: an
  adult's `wages`, `selfEmployment`, `pension`; a household amount (`rentalIncome`, `interest`, `dividends`,
  `capitalGains`, …); `incomes:<kind>` for the domestic income records of that kind; `<field>*<bp>` for an income that
  enters the base at bp/10000 of its amount (a gain with an inclusion rate): the base falls by the deduction. -/
  against : List String := deductDefault
  /-- `some s`: the deduction is claimed instead of a standard deduction of `s` (from the person's object and the
  household object): the person's deductions with this option are added up and their excess over `s` is deducted
  once. `none`: the deduction is in addition to any standard deduction. -/
  std : Option (Json → Json → Int) := none

structure DispRule where
  key : TaxKernel.InputKey
  name : String
  statute : String
  /-- the disposal as the statute reads it (`none`: no disposal for the tax) and an amount added to `charitable` -/
  rw : Json → Option Json × Int

/-! ## Generic part -/

def hhJ (g : CanonGlobal) : Json := g.household.raw

def withHh (g : CanonGlobal) (h : Json) : CanonGlobal :=
  match parseCanon h with
  | .ok c => { g with household := c, raw := if TaxKernel.K.«household».has g.raw then g.raw.setObjVal! TaxKernel.K.«household».name h else h }
  | .error _ => g

def chargesOf (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge := (m.computeGlobal args g).charges

def sumOf (cs : List Charge) (o : Oecd) (b : Bearer) (l : Level) : Int :=
  isum ((cs.filter (fun c => c.oecd == o && c.bearer == b && c.level == l)).map (·.due))

def pitOf (cs : List Charge) : Int := isum ((cs.filter (fun c => c.oecd == .pit)).map (·.due))

/-- The charges the model computes on `g'` less those on `g`, heading by heading. -/
def delta (m : GlobalModel) (args : List String) (g g' : CanonGlobal) (hd : Heads) (name statute : String)
    (base : Int) : List Charge :=
  let a := (chargesOf m args g').filter hd.sel
  let b := (chargesOf m args g).filter hd.sel
  let keys := ((a ++ b).map (fun c => (c.oecd, c.bearer, c.level))).eraseDups
  keys.filterMap fun (o, br, lv) =>
    let d := sumOf a o br lv - sumOf b o br lv
    if d == 0 then none else some (flatCharge o name d (level := lv) (bearer := br) (statute := statute) (base := base))

/-- Deduct `x` from an adult's wages, then self-employment, then pension. -/
def deductFrom (a : Json) (x : Int) : Json :=
  let w := min x (pos (TaxKernel.K.«wages».int a))
  let s := min (x - w) (pos (TaxKernel.K.«selfEmployment».int a))
  let p := min (x - w - s) (pos (TaxKernel.K.«pension».int a))
  addI (addI (TaxKernel.K.«wages».addInt a (-w)) "selfEmployment" (-s)) "pension" (-p)

def adultFields : List String := ["wages", "selfEmployment", "pension", "age"]

/-- Add to a field of adult `i` (an adult field) or of the household (any other field). -/
def addTo (h : Json) (i : Nat) (field : String) (x : Int) : Json :=
  if adultFields.contains field then mapIdx h "adults" i (fun a => addI a field x) else addI h field x

/-- A field of `against`: its name and the rate (bp) at which it enters the base. -/
def fieldRate (f : String) : String × Int :=
  match f.splitOn "*" with
  | [n, r] => (n, let v := r.toInt?.getD 10000; if v ≤ 0 then 10000 else v)
  | _ => (f, 10000)

def kindName (k : String) : String := (IncomeKind.ofString k).name

/-- Domestic income records of a kind (as the kernel reads the kind). -/
def incAmt (g : CanonGlobal) (k : String) : Int :=
  isum ((((TaxKernel.K.«incomes».arr g.raw).toList).filter (fun j => kindName (TaxKernel.K.«kind».str j) == kindName k && !TaxKernel.K.«foreign».bool j)).map
    (fun j => pos (TaxKernel.K.«amount».int j)))

/-- Reduce the domestic income records of a kind by `d`, record by record. -/
def cutIncomes (g : CanonGlobal) (k : String) (d : Int) : CanonGlobal :=
  if d ≤ 0 then g else
  let (ys, _) := ((TaxKernel.K.«incomes».arr g.raw).toList).foldl (fun (acc : List Json × Int) j =>
    let (out, left) := acc
    if left > 0 && kindName (TaxKernel.K.«kind».str j) == kindName k && !TaxKernel.K.«foreign».bool j then
      let c := min left (pos (TaxKernel.K.«amount».int j))
      (out ++ [TaxKernel.K.«amount».setInt j (TaxKernel.K.«amount».int j - c)], left - c)
    else (out ++ [j], left)) ([], d)
  { g with incomes := ys.map parseIncome, raw := g.raw.setObjVal! TaxKernel.K.«incomes».name (Json.arr ys.toArray) }

/-- Deduct `x` from the incomes `fs` of adult `i` in order, each at most what it brings into the base. -/
def deductOn (g : CanonGlobal) (i : Nat) (fs : List String) (x : Int) : CanonGlobal :=
  (fs.foldl (fun (acc : CanonGlobal × Int) f =>
    let (g, left) := acc
    if left ≤ 0 then acc else
    let (n, r) := fieldRate f
    let h := hhJ g
    let isInc := n.startsWith "incomes:"
    let held := pos (if isInc then incAmt g ((n.splitOn ":").getD 1 "")
      else if adultFields.contains n then num (((TaxKernel.K.«adults».arr h).toList).getD i Json.null) n else num h n)
    let c := min left (bp held r)
    let cut := if r == 10000 then c else min held (c * 10000 / r)
    let g' := if cut == 0 then g else if isInc then cutIncomes g ((n.splitOn ":").getD 1 "") cut
      else if adultFields.contains n then withHh g (mapIdx h "adults" i (fun a => addI a n (-cut)))
      else withHh g (addI h n (-cut))
    (g', left - c)) (g, x)).1

structure St where
  g : CanonGlobal
  out : List Charge := []
  /-- deductions claimed instead of a standard deduction: (adult index, amount, rule), deducted together at the end -/
  pool : List (Nat × Int × Rule) := []

/-- The child's own return: the child as the only person of a household (same year, date, region). -/
def childLine (g : CanonGlobal) (i : Nat) (age : Int) (field : String) (x : Int) : CanonGlobal :=
  let ad := Json.mkObj [("age", toJson age), ("wages", toJson (0 : Int))]
  let hc := Json.mkObj [("id", Json.str s!"{g.id}#child{i + 1}"), ("year", toJson g.year),
    ("adults", Json.arr #[if adultFields.contains field then setI ad field x else ad]), ("married", Json.bool false),
    ("children", Json.arr #[])]
  let hc := if adultFields.contains field then hc else setI hc field x
  let hc := ["region", "usState", "provinceDec31", "canton", "municipality", "state"].foldl
    (fun acc k => if has (hhJ g) k then acc.setObjVal! k ((hhJ g).getObjValD k) else acc) hc
  match parseCanon hc with
  | .ok c =>
    let raw := ["disposals", "transfers", "incomes", "assets", "purchases", "consumption", "property", "flows",
      "documents", "securitiesTrades", "gambling", "company", "incomePayers", "netWealth"].foldl
      (fun acc k => if has acc k then acc.setObjVal! k Json.null else acc) g.raw
    { g with household := c, incomes := [], assets := [], disposals := [], transfers := [], purchases := [],
             consumption := [], raw := if TaxKernel.K.«household».has g.raw then raw.setObjVal! TaxKernel.K.«household».name hc else hc }
  | .error _ => g

/-- The second adult of a line alone, as a single person (same year, date, region). -/
def soloLine (g : CanonGlobal) (ad : Json) : CanonGlobal :=
  let hc := Json.mkObj [("id", Json.str s!"{g.id}#spouse"), ("year", toJson g.year), ("adults", Json.arr #[ad]),
    ("married", Json.bool false), ("children", Json.arr #[])]
  let hc := ["region", "usState", "provinceDec31", "canton", "municipality", "state"].foldl
    (fun acc k => if has (hhJ g) k then acc.setObjVal! k ((hhJ g).getObjValD k) else acc) hc
  match parseCanon hc with
  | .ok c =>
    let raw := ["disposals", "transfers", "incomes", "assets", "purchases", "consumption", "property", "flows",
      "documents", "securitiesTrades", "gambling", "company", "incomePayers", "netWealth"].foldl
      (fun acc k => if has acc k then acc.setObjVal! k Json.null else acc) g.raw
    { g with household := c, incomes := [], assets := [], disposals := [], transfers := [], purchases := [],
             consumption := [], raw := if TaxKernel.K.«household».has g.raw then raw.setObjVal! TaxKernel.K.«household».name hc else hc }
  | .error _ => g

/-- Charges `a` less charges `b`, heading by heading. -/
def deltaCs (a b : List Charge) (name statute : String) (base : Int) : List Charge :=
  let keys := ((a ++ b).map (fun c => (c.oecd, c.bearer, c.level))).eraseDups
  keys.filterMap fun (o, br, lv) =>
    let d := sumOf a o br lv - sumOf b o br lv
    if d == 0 then none else some (flatCharge o name d (level := lv) (bearer := br) (statute := statute) (base := base))

/-- CGI83(2°), all 2025/2026 official versions: « En cas d'excédent,
celui-ci est ajouté à la rémunération » concerns taxable income. The pension
contribution is not a second cash payment for CSSL242-1 payroll. CGI82 includes
housing benefits in ordinary remuneration; housing is booked before pension.
Official version IDs/hashes are in ownfr/pension_payroll_sources.md. -/
def pensionCashWages (a : Json) : Int :=
  if TaxKernel.K.«_frPensionCashWages».has a then TaxKernel.K.«_frPensionCashWages».int a
  else TaxKernel.K.«wages».int a + pos (TaxKernel.K.«employerHousingValue».int a) -- CGI82: « avantages ... en nature ».

/-- CSS art. R. 613-17 (DILA LEGI, version in force since 8 July 2019): "La valeur du plafond de la sécurité sociale
retenue pour le calcul des cotisations dues par les travailleurs indépendants est la valeur annuelle de ce plafond
... En cas de période d'affiliation inférieure à une année, cette valeur est réduite au prorata de la durée
d'affiliation." Input: `adults[].frAffiliationDays` (days of affiliation in the year, 1 to 364); absent = the whole
year. -/
def frAffPass (person : Json) (pass : Int) : Int :=
  let d := TaxKernel.K.«frAffiliationDays».int person
  if 0 < d && d < 365 then divR .halfUp (pass * d) 365 else pass

/-- CSS L. 136-3 III « abattement de 26 % »; D. 136-5 I-II bounds « 1,76 % » and « 130 % » of PASS.
Real-regime self-employment base in cents; `pass` and `x` in euros. -/
def frRealBaseCents (pass x : Int) : Int :=
  let abatCents := min (pass * 130) (max (divR .halfUp (pass * 176) 100) (x * 26))
  pos (x * 100 - abatCents)

/-- CSS D. 613-1: « Nul » up to 110 % PASS; « [(3,10 %) / (0,3 × PSS)] × (r - 1,1 × PSS) » to 140 %;
« Egal à 3,10 % » from 140 %. CSS L. 133-10 whole-euro rounding. Base in cents. -/
def frFamilyAmt (pass baseCents : Int) : Int :=
  if baseCents ≤ pass * 110 then 0
  else if baseCents ≥ pass * 140 then divR .halfUp (baseCents * 310) 1000000
  else divR .halfUp (baseCents * 310 * (baseCents - pass * 110)) (pass * 30 * 1000000)

/-- CSS D. 621-3 I / D. 632-1-2: assessed base between a minimum (bp of PASS) and a cap (multiples of PASS), in cents. -/
def frInsuranceAssessed (pass minimumBp capPass baseCents : Int) : Int :=
  min (pass * 100 * capPass) (max (divR .halfUp (pass * minimumBp) 100) baseCents)

/-- CSS D. 633-3 I-II « 17,15 % » capped plus « 0,72 % »; D. 635-7 « 8,1 % » to one PASS, « 9,1 % » to
« quatre fois » PASS. Numerator over 1e6 (cents × bp). -/
def frPensionNumerator (pass assessed : Int) (complementary : Bool) : Int :=
  if complementary then
    min assessed (pass * 100) * 810 + pos (min assessed (pass * 400) - pass * 100) * 910
  else min assessed (pass * 100) * 1715 + assessed * 72

/-- CT R. 1234-2: « Un quart de mois » per year up to ten years, « Un tiers de mois » beyond (months of service). -/
def frTermLegalCents (salary months : Int) : Int :=
  salary * min months 120 / 48 + salary * pos (months - 120) / 36

/-- CGI art. 80 duodecies 1(3°): exempt part = max(legal minimum, min(6 PASS, max(2 × prior gross, half the payment))),
never above the payment. Cents, `pass` in euros. -/
def frTermExPit (payment minimum pass prior : Int) : Int :=
  min payment (max minimum (min (6 * pass * 100) (max (2 * prior) (payment / 2))))

/-- CGI art. 154 quinquies I: « 3,8 points » (CSG 3,8 %), « 4,2 points » (6,6 %), « 5,9 points » (8,3 %). -/
def frPensionCsgDedBp (rateBp : Int) : Int :=
  if rateBp == 430 then 380 else if rateBp == 740 then 420 else 590

def runAct (m : GlobalModel) (args : List String) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :=
  let g := st.g
  let h := hhJ g
  let ai := if r.who == .adult then i else 0
  match a with
  | .capturePensionWages =>
    let h' := mapIdx h "adults" ai (fun a => TaxKernel.K.«_frPensionCashWages».setInt a (TaxKernel.K.«wages».int a))
    { st with g := withHh g h' }
  | .pensionPayroll =>
    -- CGI83(2°): taxable remuneration is distinct from CSSL242-1 remuneration.
    -- Compare payroll once, using the salary recorded before the PIT inclusion.
    let cash := pensionCashWages person
    let before := withHh g (mapIdx h "adults" ai (fun a => TaxKernel.K.«wages».setInt a cash))
    let payroll := withHh before (mapIdx (hhJ before) "adults" ai (fun a => TaxKernel.K.«wages».addInt a x))
    { st with out := st.out ++ delta m args before payroll .ssc r.name r.statute x }
  | .add field hd =>
    let g' := withHh g (if r.who == .child && adultFields.contains field then addTo h 0 field x else addTo h ai field x)
    { st with g := g', out := st.out ++ delta m args g g' hd r.name r.statute x }
  | .deduct =>
    match r.std with
    | some _ => { st with pool := st.pool ++ [(ai, x, r)] }
    | none =>
      let g' := if r.against == deductDefault then withHh g (mapIdx h "adults" ai (fun a => deductFrom a x))
        else deductOn g ai r.against x
      { st with g := g', out := st.out ++ delta m args g g' .pit r.name r.statute x }
  | .flat name rate =>
    let t := bp x rate
    if t == 0 then st else { st with out := st.out ++ [flatCharge .pit name t (statute := r.statute) (base := x)] }
  | .scale name bands mult =>
    let t := bp (bandTax bands x) mult
    if t == 0 then st else { st with out := st.out ++ [flatCharge .pit name t (statute := r.statute) (base := x)] }
  | .spread field n =>
    let n := max 1 n
    let g' := withHh g (addTo h ai field (x / n))
    let t := n * (pitOf (chargesOf m args g') - pitOf (chargesOf m args g))
    if t == 0 then st else { st with out := st.out ++ [flatCharge .pit r.name t (statute := r.statute) (base := x)] }
  | .credit name rate cap refundable =>
    let c0 := capAt cap (bp x rate)
    let c := if refundable then c0 else min c0 (pos (pitOf (chargesOf m args g) + pitOf st.out))
    if c == 0 then st else { st with out := st.out ++ [flatCharge .pit name (-c) (statute := r.statute) (base := x)] }
  | .own field =>
    let gc := childLine g i (TaxKernel.K.«age».int person) field x
    let cs := (chargesOf m args gc).filter (Heads.income.sel)
    let cs := (cs.filter (fun c => c.due != 0)).map (fun c => { c with tax := s!"{r.name}: {c.tax}", event := s!"child {i + 1}" })
    { st with out := st.out ++ cs }
  | .ownPit field =>
    let gc := childLine g i (TaxKernel.K.«age».int person) field x
    let cs := (chargesOf m args gc).filter (Heads.pit.sel)
    let cs := (cs.filter (fun c => c.due != 0)).map (fun c => { c with tax := s!"{r.name}: {c.tax}", event := s!"child {i + 1}" })
    { st with out := st.out ++ cs }
  | .alias key =>
    let h' := if r.who == .adult then mapIdx h "adults" i (fun a => addI a key x)
      else if r.who == .child then mapIdx h "children" i (fun a => addI a key x) else addI h key x
    let g' := withHh g h'
    { st with g := g', out := st.out ++ delta m args g g' .every r.name r.statute x }
  | .copy field =>
    let h' := if r.who == .household then h.setObjVal! field (h.getObjValD r.key)
      else if r.who == .adult then mapIdx h "adults" i (fun a => a.setObjVal! field (a.getObjValD r.key))
      else mapIdx h "children" i (fun a => a.setObjVal! field (a.getObjValD r.key))
    let g' := withHh g h'
    { st with g := g', out := st.out ++ delta m args g g' .every r.name r.statute x }
  | .separate =>
    match (TaxKernel.K.«adults».arr h).toList with
    | a0 :: a1 :: _ =>
      let g1 := withHh g ((h.setObjVal! TaxKernel.K.«adults».name (Json.arr #[a0])).setObjVal! TaxKernel.K.«married».name (Json.bool false))
      let g2 := soloLine g a1
      { st with out := st.out ++ deltaCs (chargesOf m args g1 ++ chargesOf m args g2) (chargesOf m args g) r.name r.statute x }
    | _ => st
  | .levy o br lv name rate =>
    let t := bp x rate
    if t == 0 then st else
    { st with out := st.out ++ [flatCharge o name t (level := lv) (bearer := br) (statute := r.statute) (base := x)] }
  | .levyRounded o br lv name rate =>
    -- CSSL133-10 (2015-01-01 onward): « arrondi à l'euro le plus proche »;
    -- « La fraction d'euro égale à0,50 est comptée pour1 ». Both2025/2026.
    let t := divR .halfUp (x * rate) BP
    if t == 0 then st else
    { st with out := st.out ++ [flatCharge o name t (level := lv) (bearer := br) (statute := r.statute) (base := x)] }
  | .realActivityLevy pass rateBp =>
    let pass := frAffPass person pass
    -- CSS L. 136-3 III: « abattement de 26 % »; D. 136-5 I-II: « 1,76 % » and « 130 % » of PASS.
    let baseCents := frRealBaseCents pass x
    -- CSS L. 136-8 I(1°) « 9,2 % » CSG; ordonnance 96-50 art. 19 « 0,5 % » CRDS;
    -- CSS L. 133-10: « arrondi à l'euro le plus proche » for each contribution.
    let t := divR .halfUp (baseCents * rateBp) 1000000
    if t == 0 then st else
    { st with out := st.out ++ [flatCharge .sscSelf r.name t (level := .social) (bearer := .entity)
        (statute := r.statute) (base := divR .halfUp baseCents 100)] }
  | .realActivityHealth pass =>
    let pass := frAffPass person pass
    -- CSSL131-6I/L136-3III and D136-5: ordinary real activity base,26%
    -- abatement bounded by «1,76%» and «130%» PASS, both2025/2026.
    let baseCents := frRealBaseCents pass x
    let t := frHealthAmount pass baseCents
    if t == 0 then st else
    { st with out := st.out ++ [flatCharge .sscSelf r.name t (level := .social) (bearer := .entity)
        (statute := r.statute) (base := divR .halfUp baseCents 100)] }
  | .realActivityFamily pass =>
    let pass := frAffPass person pass
    -- CSS L.613-1 and D.613-1 (decree 2024-688, periods from 2025): allocations familiales of the
    -- travailleur indépendant on the L.131-6 base (L.136-3 III « abattement de 26 % », D.136-5 bounds).
    -- D.613-1: 1° « Nul lorsque ce revenu est inférieur ou égal à 110 % » of the PASS; 2° between 110 %
    -- and 140 %: « Taux = [(3,10 %) / (0,3 × PSS)] × (r - 1,1 × PSS) »; 3° « Egal à 3,10 % » from 140 %.
    let baseCents := frRealBaseCents pass x
    -- CSS L.133-10: « arrondi à l'euro le plus proche » for the annual contribution.
    let t := frFamilyAmt pass baseCents
    if t == 0 then st else
    { st with out := st.out ++ [flatCharge .sscSelf r.name t (level := .social) (bearer := .entity)
        (statute := r.statute) (base := divR .halfUp baseCents 100)] }
  | .realActivityInsurance pass minimumBp capPass rateBp =>
    let pass := frAffPass person pass
    -- CSS L.136-3 III / D.136-5: « 26 % », with « 1,76 % » / « 130 % » PASS bounds.
    let baseCents := frRealBaseCents pass x
    -- CSS D.621-3 I: minimum « 40 % », cap « cinq fois » PASS, « 0,50 % ».
    -- CSS D.632-1/2: minimum « 11,5 % », « dans la limite du plafond », « 1,3 % ».
    let assessed := frInsuranceAssessed pass minimumBp capPass baseCents
    let t := divR .halfUp (assessed * rateBp) 1000000 -- CSS L.133-10, annual whole-euro contribution.
    if t == 0 then st else
    { st with out := st.out ++ [flatCharge .sscSelf r.name t (level := .social) (bearer := .entity)
        (statute := r.statute) (base := divR .halfUp assessed 100)] }
  | .realActivityPension pass minimumCents complementary =>
    let pass := frAffPass person pass
    -- CSS D.633-2: the 450-hour minimum base is "sans application du deuxième alinéa de l'article R. 613-17" (not
    -- prorated) and applies only where the affiliation is "au moins égale à quatre-vingt-dix jours" in the year.
    let minimumCents := if 0 < TaxKernel.K.«frAffiliationDays».int person && TaxKernel.K.«frAffiliationDays».int person < 90 then 0 else minimumCents
    -- CSS L.136-3 III / D.136-5: « abattement de 26 % », bounded by « 1,76 % » / « 130 % » of PASS.
    let baseCents := frRealBaseCents pass x
    let assessed := if complementary then baseCents else max minimumCents baseCents
    -- CSS D.633-2: full-year ordinary active workers, minimum « 450 fois » the January hourly SMIC.
    -- CSS D.633-3 I-II: « 17,15 % » capped plus « 0,72 % » on the entire assessment base.
    -- CSS D.635-7(1°)-(2°): « 8,1 % » through one PASS, then « 9,1 % » through « quatre fois » PASS.
    let numerator := frPensionNumerator pass assessed complementary
    -- CSS L.133-10: « arrondi à l'euro le plus proche » for the whole annual contribution.
    let t := divR .halfUp numerator 1000000
    if t == 0 then st else
    { st with out := st.out ++ [flatCharge .sscSelf r.name t (level := .social) (bearer := .entity)
        (statute := r.statute) (base := divR .halfUp assessed 100)] }
  | .termination pass =>
    -- CGI art. 80 duodecies 1(3°): « rémunération annuelle brute ... au cours
    -- de l'année civile précédant »; statutory/collective minimum is uncapped.
    -- Official DILA F987, verified 2026-11-20, quotes both 2025/2026 limits.
    let cents (k : String) := if has person (k ++ "Cents") then pos (num person (k ++ "Cents"))
      else 100 * pos (num person k)
    let payment := 100 * x
    let prior := cents "terminationPreviousYearGross"
    -- CT R.1234-2/4 (2017-09-27 onward): « Un quart de mois » up to ten
    -- years, « Un tiers de mois » thereafter; reference salary is supplied
    -- after the statutory comparison of the twelve- and three-month means.
    let months := pos (TaxKernel.K.«terminationServiceMonths».int person)
    let salary := cents "terminationReferenceMonthlySalary"
    let legal := frTermLegalCents salary months
    let minimum := max legal (cents "terminationStatutoryMinimum")
    let exPit := frTermExPit payment minimum pass prior
    -- CSS L.242-1 II(7°): two PASS; all subject above ten PASS.
    let exSocial := if x > 10 * pass then 0 else min exPit (2 * pass * 100)
    let pitPart := divR .halfUp (pos (payment - exPit)) 100
    let socialPart := divR .halfUp (pos (payment - exSocial)) 100
    let gp := withHh g (mapIdx h "adults" ai (fun a => TaxKernel.K.«wages».addInt a pitPart))
    -- Independent payroll base: the PIT-only inclusion must not become wages
    -- for the social calculation and then be added for a second time.
    let gs := withHh g (mapIdx h "adults" ai (fun a => TaxKernel.K.«wages».setInt a (TaxKernel.K.«wages».int person + socialPart)))
    let g0 := withHh g (mapIdx h "adults" ai (fun a => TaxKernel.K.«wages».setInt a (TaxKernel.K.«wages».int person)))
    let pc := delta m args g gp .pit r.name r.statute pitPart
    let sc := delta m args g0 gs .ssc r.name r.statute socialPart
    -- CSS L.136-1-1 III(5°): lower of the legal/collective minimum and the
    -- contribution exemption; no 1.75% wage abatement on this indemnity.
    -- CSS L.136-8 I(1°) « 9,2 % » and ordinance 96-50 art.19 « 0,5 % ».
    let exCsg := if x > 10 * pass then 0 else min minimum exSocial
    let csgBase := pos (payment - exCsg)
    let gross := pos (TaxKernel.K.«wages».int person)
    let payrollAbatement := bp (pos (min (gross + socialPart) (4 * pass) - min gross (4 * pass))) 175
    let payrollCsgBase := 100 * pos (socialPart - payrollAbatement)
    -- The absence of a supplied legal/collective minimum is not a zero minimum.
    let minimumKnown := TaxKernel.K.«terminationStatutoryMinimum».has person || TaxKernel.K.«terminationStatutoryMinimumCents».has person ||
      ((TaxKernel.K.«terminationReferenceMonthlySalary».has person || TaxKernel.K.«terminationReferenceMonthlySalaryCents».has person) &&
       TaxKernel.K.«terminationServiceMonths».has person)
    let extra := if minimumKnown || x > 10 * pass then
      divR .halfUp (pos (csgBase - payrollCsgBase) * 970) 1000000 else 0
    let cs := if extra == 0 then [] else
      [flatCharge .sscEmployee "CSG et CRDS sur indemnité de licenciement" extra
        (level := .social) (bearer := .entity) (statute := r.statute)
        (base := divR .halfUp (pos (csgBase - payrollCsgBase)) 100)]
    { st with g := gp, out := st.out ++ pc ++ sc ++ cs }
  | .pensionSocial rateBp =>
    -- CSS L. 136-8 II-III bis, ordonnance 96-50 arts. 14/19, CSS L. 137-41:
    -- combined pension CSG, CRDS and CASA, rounded once at annual model precision.
    let t := divR .halfUp (x * rateBp) BP
    -- CGI art. 154 quinquies I (2023-03-11 to 2026-06-27, then 2026-06-27 onward):
    -- « 3,8 points » at 3.8 % CSG, « 4,2 points » at 6.6 %, « 5,9 points » at
    -- 8.3 %, deductible « du montant brut des sommes payées ».
    let dedBp := frPensionCsgDedBp rateBp
    let deductible := divR .halfUp (x * dedBp) BP
    let g' := withHh g (mapIdx h "adults" ai (fun a => TaxKernel.K.«pension».addInt a (-deductible)))
    let pitDelta := delta m args g g' .pit "CSG déductible sur pension de retraite"
      "CGI art. 154 quinquies I; CSS L. 136-8 II; ordinary pension CSG deductible from gross pension" deductible
    if t == 0 then st else
    { st with g := g', out := st.out ++ [flatCharge .sscSelf r.name t (level := .social) (bearer := .entity)
        (statute := r.statute) (base := x)] ++ pitDelta }
  | .average name =>
    let a0 := ((TaxKernel.K.«adults».arr h).toList).getD ai Json.null
    let inc := pos (TaxKernel.K.«wages».int a0 + TaxKernel.K.«selfEmployment».int a0 + TaxKernel.K.«pension».int a0)
    let t := if inc == 0 then 0 else x * pos (pitOf (chargesOf m args g)) / inc
    if t == 0 then st else { st with out := st.out ++ [flatCharge .pit name t (statute := r.statute) (base := x)] }
  | .sub field hd =>
    let g' := withHh g (mapIdx h "adults" ai (fun a => addI a field (-(min x (pos (num a field))))))
    { st with g := g', out := st.out ++ delta m args g g' hd r.name r.statute x }

def people (r : Rule) (h : Json) : List (Nat × Json) :=
  match r.who with
  | .adult => ((TaxKernel.K.«adults».arr h).toList).zipIdx.map (fun (a, i) => (i, a))
  | .child => ((TaxKernel.K.«children».arr h).toList).zipIdx.map (fun (a, i) => (i, a))
  | .household => [(0, h)]

/-- CSSL136-3 I(1°): ordinary service profit may be supplied as receipts less
costs or as an explicitly identified net amount before own contributions. -/
def ruleInputPresent (r : Rule) (p : Json) : Bool :=
  has p r.key || r.otherKeys.any (has p)

def runRule (m : GlobalModel) (args : List String) (h0 : Json) (st : St) (r : Rule) : St :=
  (people r h0).foldl (fun st (i, p) =>
    if !ruleInputPresent r p then st else
    let x := r.taxable p h0
    if x == 0 then st else r.acts.foldl (runAct m args r i p x) st) st

def dispOf (g : CanonGlobal) : List Json := (TaxKernel.K.«disposals».arr g.raw).toList

/-- One disposal through every rule whose key it gives, in order (`none`: no disposal any more). -/
def dispOne (ds : List DispRule) (d : Json) : Option Json × Int :=
  ds.foldl (fun (acc : Option Json × Int) r =>
    match acc with
    | (some e, c) => if has e r.key && e.getObjValD r.key != Json.bool false then (let (e', c') := r.rw e; (e', c + c')) else (some e, c)
    | (none, c) => (none, c)) (some d, 0)

def runDisp (m : GlobalModel) (args : List String) (ds : List DispRule) (st : St) : St :=
  let g := st.g
  let xs := dispOf g
  let used := ds.filter (fun r => xs.any (fun d => has d r.key))
  if used.isEmpty then st else
  let rs := xs.map (dispOne ds)
  let ys := rs.filterMap (·.1)
  let chr := isum (rs.map (·.2))
  -- no rule changed a disposal (its keys at their neutral values): nothing to re-run
  if chr == 0 && ys == xs then st else
  -- a disposal no rule changed keeps the record the model parsed; a changed one is parsed from its new JSON
  let ds1 := if g.disposals.length == xs.length then
      (xs.zip (rs.zip g.disposals)).filterMap (fun (x, r, o) => r.1.map (fun y => if y == x then o else parseDisposal y))
    else ys.map parseDisposal
  let g1 := { g with disposals := ds1, raw := g.raw.setObjVal! TaxKernel.K.«disposals».name (Json.arr ys.toArray) }
  let g' := if chr == 0 then g1 else withHh g1 (TaxKernel.K.«charitable».addInt (hhJ g1) chr)
  { g := g', out := st.out ++ delta m args g g' .every (String.intercalate ", " (used.map (·.name)))
      (String.intercalate "; " (used.map (·.statute))) 0 }

def present (rs : List Rule) (ds : List DispRule) (g : CanonGlobal) : Bool :=
  let h := hhJ g
  rs.any (fun r => (people r h).any (fun (_, p) => ruleInputPresent r p)) || ds.any (fun r => (dispOf g).any (fun d => has d r.key))

/-- The deductions claimed instead of a standard deduction, person by person: their sum less the standard deduction
(the first such rule's `std`), taken from the first such rule's `against`. -/
def runPool (m : GlobalModel) (args : List String) (h0 : Json) (st : St) : St :=
  ((st.pool.map (·.1)).eraseDups).foldl (fun st i =>
    let ps := st.pool.filter (·.1 == i)
    match ps.head? with
    | none => st
    | some (_, _, r) =>
      let tot := isum (ps.map (·.2.1))
      let person := if r.who == .adult then ((TaxKernel.K.«adults».arr h0).toList).getD i Json.null else h0
      let s := match r.std with | some f => f person h0 | none => 0
      let x := pos (tot - s)
      if x == 0 then st else
      let g' := if r.against == deductDefault then withHh st.g (mapIdx (hhJ st.g) "adults" i (fun a => deductFrom a x))
        else deductOn st.g i r.against x
      let nm := String.intercalate ", " ((ps.map (·.2.2.name)).eraseDups)
      let sta := String.intercalate "; " ((ps.map (·.2.2.statute)).eraseDups)
      { st with g := g', out := st.out ++ delta m args st.g g' .pit nm sta x }) st

def runAll (m : GlobalModel) (rs : List Rule) (ds : List DispRule) (args : List String) (g : CanonGlobal) : List Charge :=
  let st := runDisp m args ds { g := g }
  let st := rs.foldl (runRule m args (hhJ g)) st
  (if st.pool.isEmpty then st else runPool m args (hhJ g) st).out

def familyName : String := "household concepts (optional inputs)"

def family (m : GlobalModel) (rs : List Rule) (ds : List DispRule) : Family :=
  { name := familyName, covers := [],
    run := fun args g _ => if g.entity == .company || !present rs ds g then [] else runAll m rs ds args g }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A line without the concept keys: the family books nothing. -/
theorem family_none (m : GlobalModel) (rs : List Rule) (ds : List DispRule) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : present rs ds g = false) : (family m rs ds).run args g prev = [] := by
  simp [family, h]

/-- BOI-RSA-BASE-20-20 II-C-1-b §240 (16 April 2024, current held version):
« forfait annuel ... ajusté au prorata du nombre de mois ... disposition effective ».
The post-1-February-2025 route has at most 11 calendar months in 2025.
For a purchased non-electric car, companyCarLegacyPlacement asserts continued
eligibility for the earlier valuation (e.g. continuous availability from 1 January
2025). BOI §240 gives « 9 % du coût d'achat TTC »; the Ministry's JO Sénat
answer 05279 (5 November 2026) confirms earlier placements retain their treatment. -/
def frCarLegacy (year : Int) (a : Json) : Bool :=
  if TaxKernel.K.«carFuelType».str a == "electric" then false else
  if TaxKernel.K.«companyCarLegacyPlacement».has a then TaxKernel.K.«companyCarLegacyPlacement».bool a else
  -- CNAV2025/16 p5, arrêté25February2025 art3: full-year2025 availability
  -- starts before1February, hence9%/12%. This is the annual input convention,
  -- not an inferred date; an explicit cohort flag overrides it.
  year == 2025 && (!TaxKernel.K.«companyCarAvailableMonths».has a || TaxKernel.K.«companyCarAvailableMonths».int a == 12)

def frCarMonths? (year : Int) (a : Json) : Option Int :=
  if TaxKernel.K.«companyCarAvailableMonths».has a then
    match (a.getObjValAs? Int "companyCarAvailableMonths").toOption with
    | some months => if 0 ≤ months && months ≤ (if year == 2025 && !frCarLegacy year a then 11 else 12) then some months else none
    | none => none
  else if year == 2025 && !frCarLegacy year a then none else some 12

def frCarPeriodIssues (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => 0 < TaxKernel.K.«companyCarListPrice».int a &&
      TaxKernel.K.«carFuelType».str a != "electric" && (frCarMonths? g.year a).isNone) then
    ["FR company-car benefit unassessed: the purchased non-electric route needs valid companyCarAvailableMonths (0 to 11 for a new placement in 2025, otherwise 0 to 12); a missing or inconsistent period does not establish a tax exemption. An ordinary annual input represents full-year availability; an explicit new2025 placement needs its actual months."]
  else if g.year == 2025 && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a =>
      0 < TaxKernel.K.«companyCarListPrice».int a && TaxKernel.K.«carFuelType».str a != "electric" &&
      !TaxKernel.K.«companyCarLegacyPlacement».has a &&
      (!TaxKernel.K.«companyCarAvailableMonths».has a || TaxKernel.K.«companyCarAvailableMonths».int a == 12)) then
    ["FR company-car annual-input convention: without a cohort declaration, a full-year2025 purchased non-electric car uses the legacy January valuation. This does not establish the actual placement date. For a placement from1February2025, supply companyCarLegacyPlacement=false and actual companyCarAvailableMonths; for partial-year legacy availability, supply companyCarLegacyPlacement=true and actual months."]
  else []

/-- CSSL131-6 I / L136-3 I(1°)-(2°),III: an explicit ordinary
non-agricultural real-regime profit, net of necessary operating costs but before
own contributions and the statutory abatement. It is the complete social-base
profit for this adult; other receipt/income fields are not added to it.
This input asserts the ordinary real regime; a contradictory or malformed
simplifiedRegime declaration does not establish that assertion. -/
def frDirectRealProfit? (a : Json) : Option Int :=
  if !TaxKernel.K.«frIndependentRealProfit».has a then none else
  if TaxKernel.K.«simplifiedRegime».has a &&
      (a.getObjValAs? Bool "simplifiedRegime").toOption != some false then none else
  match (a.getObjValAs? Int "frIndependentRealProfit").toOption with
  | some profit => if 0 ≤ profit then some profit else none
  | none => none

/-- CSS L613-7 I and D613-4 I: the applicable contribution depends on the
statutory regime and activity category. Receipts alone establish neither.
The ordinary non-regulated liberal micro-BNC route uses profession plus a
true simplifiedRegime eligibility assertion; marriage does not remove its levy. -/
def frBusinessIssues (g : CanonGlobal) : List String :=
  if g.entity == .company || ![2025, 2026].contains g.year then [] else
  if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => (0 < TaxKernel.K.«businessRevenue».int a || 0 < TaxKernel.K.«selfEmployment».int a) &&
      (frDirectRealProfit? a).isNone &&
      ((a.getObjValAs? Bool "simplifiedRegime").toOption.isNone ||
       !["goods", "services", "profession"].contains (TaxKernel.K.«businessActivity».str a))) then
    ["FR business receipts: social assessment is incomplete because the statutory regime or activity category is missing or unrecognised. Supply simplifiedRegime and businessActivity (goods, services, or profession for ordinary non-regulated liberal activity). For an eligible ordinary micro-BNC activity, use simplifiedRegime=true and businessActivity=profession; actual receipts then bear the applicable year's micro-social rate. A zero or partial amount on unclassified receipts is not a finding of exemption, including for married households. Eligibility, no ACRE and no special regime remain declared route conditions."]
  else []

/-- CSSL136-3 I(2°) defines the activity base; L632-1/D621-3 distinguish
L631-1 affiliation. These are supplied facts, not implied by a return-box value. -/
def frRealProfessionIssues (g : CanonGlobal) : List String :=
  if g.entity == .company || ![2025, 2026].contains g.year then [] else
  if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«businessActivity».str a == "profession" &&
      TaxKernel.K.«simplifiedRegime».has a && !TaxKernel.K.«simplifiedRegime».bool a &&
      (0 < TaxKernel.K.«businessRevenue».int a || 0 < TaxKernel.K.«selfEmployment».int a) &&
      (!TaxKernel.K.«frProfessionL6311».bool a ||
       (0 < TaxKernel.K.«selfEmployment».int a && !TaxKernel.K.«frProfessionSelfEmploymentDistinct».bool a))) then
    ["FR real-regime professional activity: a positive selfEmployment amount enters the social base only with frProfessionSelfEmploymentDistinct=true (ordinary net profit before own contributions, additional to any supplied receipts less costs). CSG/CRDS use the declared activity base; this model's pension and sickness/disability tariff additionally requires frProfessionL6311=true. Other affiliations and unclassified amounts remain unassessed; a tax-return box alone does not establish these facts. The ordinary sickness/maternity tariff requires supported L631-1 coverage or frIndependentStandardHealth=true. Family/training contributions, special health schemes, relief and part-year affiliation remain outside this route."]
  else []

def frDirectRealIssues (g : CanonGlobal) : List String :=
  if g.entity == .company || ![2025, 2026].contains g.year then [] else
  if !((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«frIndependentRealProfit».has a) then [] else
  if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«frIndependentRealProfit».has a && (frDirectRealProfit? a).isNone) then
    ["FR independent social base unassessed: frIndependentRealProfit must be a nonnegative whole-euro ordinary non-agricultural real-regime profit before own contributions and statutory abatement. It conflicts with simplifiedRegime=true or a malformed regime declaration."]
  else
    ["FR independent social assessment uses the explicitly supplied frIndependentRealProfit once; tax-return selfEmployment and business receipts are not added to that base. CSG/CRDS are assessed on this ordinary real-regime base. The existing pension/insurance tariff additionally needs a supported activity and affiliation declaration; the ordinary sickness/maternity tariff additionally requires supported L631-1 coverage or frIndependentStandardHealth=true. Family/training contributions, special health schemes, relief, part-year affiliation and income-tax deductions are not certified by this input."]

/-- CSS L.136-1-1 III(5°), DILA F987 verified 2026-11-20:
« selon la plus petite des 2 limites »: legal/collective minimum and social
contribution exemption. Missing minimum facts do not establish zero liability.
This diagnostic leaves the ordinary dismissal calculation unchanged. -/
def frDismissalIssues (g : CanonGlobal) : List String :=
  if g.entity == .company || ![2025, 2026].contains g.year then [] else
  let pass := if g.year == 2025 then 47100 else 48060
  let validInt := fun (a : Json) (key : String) =>
    match (a.getObjValAs? Int key).toOption with
    | some n => 0 ≤ n
    | none => false
  let validMoney := fun (a : Json) (key : String) =>
    if has a (key ++ "Cents") then validInt a (key ++ "Cents") else validInt a key
  if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a =>
      0 < TaxKernel.K.«terminationPayment».int a && TaxKernel.K.«terminationPayment».int a ≤ 10 * pass &&
      !(validMoney a "terminationStatutoryMinimum" ||
        (validMoney a "terminationReferenceMonthlySalary" && validInt a "terminationServiceMonths"))) then
    ["FR dismissal CSG/CRDS assessment is incomplete: the legal or collective dismissal minimum is missing or invalid. Supply terminationStatutoryMinimum (or its Cents variant), or the statutory reference monthly salary and service months. A zero or partial social total does not establish exemption. Prior-year gross pay may establish the income-tax and ordinary-contribution exclusion, but does not establish the CSG/CRDS exclusion. The ordinary involuntary-dismissal route excludes notice pay, paid leave, negotiated termination, retirement and PSE; actual collective entitlement and reference salary remain input facts."]
  else []

def wrap (rs : List Rule) (ds : List DispRule) (m : GlobalModel) : GlobalModel :=
  if rs.isEmpty && ds.isEmpty then m else
  { m with
    families := m.families ++ [family m rs ds],
    unsupported := fun args g => (m.unsupported args g ++ frCarPeriodIssues g ++ frBusinessIssues g ++ frRealProfessionIssues g ++ frDirectRealIssues g ++ frDismissalIssues g).eraseDups }

/-- The model of each year with its year's rules (2025 rules before 2026). -/
def wrapDated (r25 r26 : List Rule) (d25 d26 : List DispRule) (d : DatedModel) : DatedModel :=
  { base := wrap r25 d25 d.base,
    years := d.years.map (fun m => if (m.year) ≥ 2026 then wrap r26 d26 m else wrap r25 d25 m) }

/-- The model without this layer's family (where the layer was built inside another wrapper). -/
def strip (m : GlobalModel) : GlobalModel := { m with families := m.families.filter (fun f => f.name != familyName) }

/-- The rules as the outermost layer of a dated model that already carries this family inside another layer (a
correction layer built on it): the inner family is taken out, so the rules book once and their re-runs see every other
layer. -/
def outerDated (r25 r26 : List Rule) (d25 d26 : List DispRule) (d : DatedModel) : DatedModel :=
  wrapDated r25 r26 d25 d26 { d with base := strip d.base, years := d.years.map strip }

/-! ## Common disposal rewrites (parameters per country below) -/

/-- A disposal to a connected person: market value always (`belowBp` 0), only when the price is below `belowBp` of
it (> 0), or never (< 0); `lossOut`: a loss on it is not allowed. -/
def connectedRw (belowBp : Int) (lossOut : Bool) (d : Json) : Option Json × Int :=
  if !TaxKernel.K.«buyerConnected».bool d || !TaxKernel.K.«marketValueAtDisposal».has d then (some d, 0) else
  let mv := TaxKernel.K.«marketValueAtDisposal».int d
  let p := TaxKernel.K.«proceeds».int d
  let p' := if belowBp < 0 then p else if belowBp == 0 || p < bp mv belowBp then mv else p
  let p' := if lossOut && p' < TaxKernel.K.«cost».int d + TaxKernel.K.«costs».int d then TaxKernel.K.«cost».int d + TaxKernel.K.«costs».int d else p'
  (some (TaxKernel.K.«proceeds».setInt d p'), 0)

/-- The cost of an asset received by gift or on death: its value then (`mv`) or the transferor's cost (`carry`). -/
def basisRw (gift inh spouse : Bool) (d : Json) : Option Json × Int :=
  let k := TaxKernel.K.«acquiredBy».str d
  let carry := (k == "gift" && !gift) || (k == "inheritance" && !inh) || (k == "spouseGift" && !spouse)
  let mvB := (k == "gift" && gift) || (k == "inheritance" && inh) || (k == "spouseGift" && spouse)
  if carry && TaxKernel.K.«priorOwnerCost».has d then (some (TaxKernel.K.«cost».setInt d (TaxKernel.K.«priorOwnerCost».int d)), 0)
  else if mvB && TaxKernel.K.«valueWhenAcquired».has d then (some (TaxKernel.K.«cost».setInt d (TaxKernel.K.«valueWhenAcquired».int d)), 0)
  else (some d, 0)

/-- A gift to a charity: no disposal when `noGain`; `deductMv`: its value is a gift to charity (`charitable`). -/
def charityRw (noGain deductMv : Bool) (d : Json) : Option Json × Int :=
  if !TaxKernel.K.«donatedToCharity».bool d then (some d, 0) else
  let v := TaxKernel.K.«proceeds».int d
  ((if noGain then none else some d), if deductMv then v else min v (TaxKernel.K.«cost».int d))

/-- The disposal flag the model already reads for the same fact (`k`), set to true. -/
def flagRw (k : String) (d : Json) : Option Json × Int := (some (d.setObjVal! k (Json.bool true)), 0)

/-- A gift to a charity: no disposal when `noGain`; deduction `mode` 0 none, 1 the lower of cost and value, 2 value. -/
def charityRw2 (noGain : Bool) (mode : Nat) (d : Json) : Option Json × Int :=
  if !TaxKernel.K.«donatedToCharity».bool d then (some d, 0) else
  let v := TaxKernel.K.«proceeds».int d
  ((if noGain then none else some d), if mode == 2 then v else if mode == 1 then min v (TaxKernel.K.«cost».int d) else 0)

/-! ## Optional transfer-record rewrites -/

structure TransferRule where
  key : TaxKernel.InputKey  -- L058/L057 (reviewer D4): a declared key, was a String
  name : String
  statute : String
  rw : CanonGlobal → List Json → List Json

/-- Apply each qualifying transfer fact to the records of one estate or donor. -/
def transferFamily (m : GlobalModel) (ts : List TransferRule) : Family :=
  { name := "transfer concepts (optional inputs)", covers := [], run := fun args g _ =>
    let xs := (TaxKernel.K.«transfers».arr g.raw).toList
    let used := ts.filter (fun r => xs.any (fun j => has j r.key))
    -- f29 correction (2026-11-26): on a line whose transfers the base model does not read (a flat line without
    -- `schema`: `g.transfers` is empty while the raw line has records) the rewritten list was taxed against nothing:
    -- a charge of the whole inheritance tax under the allowance's name. No allowance without the charge it reduces.
    if g.entity == .company || used.isEmpty || g.transfers.length != xs.length then [] else
      let ys := ts.foldl (fun acc r => if acc.any (fun j => has j r.key) then r.rw g acc else acc) xs
      if ys == xs then [] else
        let g1 := { g with transfers := ys.map parseTransfer }
        let g' := { g1 with raw := g.raw.setObjVal! TaxKernel.K.«transfers».name (Json.arr ys.toArray) }
        delta m args g g' .every (String.intercalate ", " (used.map (·.name)))
          (String.intercalate "; " (used.map (·.statute))) 0 }

def wrapTransfer (ts : List TransferRule) (m : GlobalModel) : GlobalModel :=
  if ts.isEmpty then m else { m with families := m.families ++ [transferFamily m ts] }

def wrapTransferDated (t25 t26 : List TransferRule) (d : DatedModel) : DatedModel :=
  let d' := { d with base := wrapTransfer t25 d.base }
  { d' with years := d.years.map (fun m =>
      if (m.year) >= 2026 then wrapTransfer t26 m else wrapTransfer t25 m) }

end FrGlobal.HouseholdConcepts

namespace FrGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## France (legifrance.gouv.fr; CGI, CSS). PASS 2025 47 100 EUR, 2026 48 060 EUR. -/

/-- CGI arts. 50-0(1) and 102 ter(1), 2025 and 2026: the ceiling uses receipts
« de l'année civile précédente ou de la pénultième année », not current receipts.
`businessRevenuePreviousYear` and `businessRevenuePenultimateYear` are annual
VAT-exclusive receipts, adjusted for a partial year where required. If those
facts are absent, `simplifiedRegime` asserts valid eligibility for this year;
`businessFirstTwoYears` records the new-business rule (Service-Public F23267). -/
def frMicro (a : Json) (lim : Int) : Bool :=
  let priorKnown := TaxKernel.K.«businessRevenuePreviousYear».has a && TaxKernel.K.«businessRevenuePenultimateYear».has a
  TaxKernel.K.«simplifiedRegime».bool a &&
    (TaxKernel.K.«businessFirstTwoYears».bool a || !priorKnown ||
      TaxKernel.K.«businessRevenuePreviousYear».int a ≤ lim || TaxKernel.K.«businessRevenuePenultimateYear».int a ≤ lim)
/-- CGI art. 50-0 1 et 102 ter: 188 700 / 77 700 EUR pour 2023-2025, 203 100 / 83 600 EUR pour 2026-2028 (révision triennale). -/
def frLim (pass : Int) (a : Json) : Int :=
  if pass ≥ 48060 then (if TaxKernel.K.«businessActivity».str a == "goods" then 203100 else 83600)
  else (if TaxKernel.K.«businessActivity».str a == "goods" then 188700 else 77700)
def frAbat (a : Json) : Int :=
  if TaxKernel.K.«businessActivity».str a == "goods" then 7100 else if TaxKernel.K.«businessActivity».str a == "profession" then 3400 else 5000

def frRules (pass bnc : Int) : List Rule := [
  { key := TaxKernel.K.«assessmentUnit», who := .household, name := "Imposition distincte des époux l'année du mariage",
    statute := "CGI art. 6, 1 (imposition commune des époux et partenaires de PACS) et 5 (l'année du mariage ou de la conclusion du PACS, les époux peuvent opter pour l'imposition distincte); the children are attached to the first adult",
    -- CGI art. 6(5): « peuvent toutefois opter pour l'imposition distincte » in the marriage year.
    taxable := fun h _ => if TaxKernel.K.«assessmentUnit».str h == "separate" && TaxKernel.K.«marriedThisYear».bool h && ((TaxKernel.K.«adults».arr h).toList).length == 2 then 1 else 0,
    acts := [.separate] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Indemnité de licenciement: impôt et contributions",
    statute := "CGI art. 80 duodecies 1 3°; CSS L.242-1 II 7°, L.136-1-1 III 5°, L.136-8 I 1°; ordonnance 96-50 arts.14/19; CT R.1234-2/4; DILA F987 verified 2026-11-20 (ordinary dismissal, excluding notice/pay for leave and PSE)",
    taxable := fun a _ => pos (TaxKernel.K.«terminationPayment».int a),
    acts := [.termination pass] },
  -- CGI82 / CSSL242-1 / L241-13III: housing is actual remuneration before
  -- the pension's separate PIT and payroll inclusions; assess it once.
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Avantage en nature logement",
    statute := "CGI art. 82; arrêté du 10 décembre 2002 art. 1-2 (logement: valeur locative ou forfait), CSS art. L242-1",
    taxable := fun a _ => TaxKernel.K.«employerHousingValue».int a, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Impôt sur le revenu: cotisations patronales de retraite supplémentaire au-delà de 8 %",
    statute := "CGI art. 83 2° (déductibles dans la limite de 8 % de la rémunération annuelle brute, plafonnée à huit PASS)",
    taxable := fun a _ => pos (TaxKernel.K.«employerPensionContribution».int a - bp (min (pensionCashWages a) (8 * pass)) 800), acts := [.capturePensionWages, .add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Cotisations sociales au-delà de 5 %",
    statute := "CSS art. L242-1 al. 6 (exclues de l'assiette dans la limite de la plus élevée de 5 % du PASS et de 5 % de la rémunération plafonnée à cinq PASS, D242-1)",
    taxable := fun a _ => pos (TaxKernel.K.«employerPensionContribution».int a - max (bp pass 500) (bp (min (pensionCashWages a) (5 * pass)) 500)), acts := [.pensionPayroll] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "CSG et CRDS sur les contributions patronales",
    statute := "CSS art. L136-1-1 III 4° (CSG 9,2 %), ordonnance 96-50 art. 14 (CRDS 0,5 %), sur 100 % des contributions sans abattement (complément à la part déjà soumise via l'excédent social)",
    taxable := fun a _ =>
      let x := pos (TaxKernel.K.«employerPensionContribution».int a)
      let w := pos (pensionCashWages a)
      let sscEx := max (bp pass 500) (bp (min w (5 * pass)) 500)
      let sTax := pos (x - sscEx)
      let abated := pos (min (w + sTax) (4 * pass) - min w (4 * pass))
      min x sscEx + bp abated 175,
    acts := [.levy .pit .entity .social "CSG et CRDS" 970] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Forfait social",
    statute := "CSS art. L137-15, L137-16 (20 % des contributions patronales exclues de l'assiette des cotisations); L133-10 (2015 onward): montant arrondi a l'euro le plus proche,0.50 pour1; annual aggregate convention",
    taxable := fun a _ =>
      -- CSSL133-10 includes « leurs assiettes déclarées »: round the
      -- existing statutory excluded amount to the declared whole-euro base.
      let cap := max (divR .halfUp (pass * 500) BP)
        (divR .halfUp (min (pensionCashWages a) (5 * pass) * 500) BP)
      min (TaxKernel.K.«employerPensionContribution».int a) cap,
    acts := [.levyRounded .sscEmployer .employer .social "Forfait social" 2000] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Bénéfice au régime réel",
    statute := "CGI art. 38, 93 (bénéfice: recettes moins charges), CSS art. L613-1 (cotisations des travailleurs indépendants sur le revenu)",
    taxable := fun a _ => if frMicro a (frLim pass a) then 0 else pos (TaxKernel.K.«businessRevenue».int a - TaxKernel.K.«businessCosts».int a),
    acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Impôt sur le revenu: régime micro (abattement forfaitaire)",
    statute := "CGI art. 50-0 1 (micro-BIC: abattement 71 % ventes, 50 % prestations; 188 700 et 77 700 EUR jusqu'en 2025, 203 100 et 83 600 EUR de 2026 à 2028), art. 102 ter (micro-BNC: 34 %, 77 700 puis 83 600 EUR)",
    taxable := fun a _ => if frMicro a (frLim pass a) then TaxKernel.K.«businessRevenue».int a - bp (TaxKernel.K.«businessRevenue».int a) (frAbat a) else 0,
    acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Cotisations micro-sociales sur le chiffre d'affaires",
    statute := "CSS art. L613-7; D613-4 (12,3 % ventes, 21,2 % prestations BIC, BNC 24,6 % en 2025 et 25,6 % en 2026)",
    taxable := fun a _ => if frMicro a (frLim pass a) then TaxKernel.K.«businessRevenue».int a else 0,
    acts := [] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Revenus d'un enfant mineur imposés au foyer",
    statute := "CGI art. 6 1 (le foyer fiscal comprend les enfants mineurs et leurs revenus)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then TaxKernel.K.«childInvestmentIncome».int c else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := TaxKernel.K.«taxFavouredAccountIncome», who := .household, name := "Dividends retained in a share savings plan",
    statute := "CGI art. 157, 5° bis; art. 163 quinquies D (income and gains in a PEA are exempt from income tax if no withdrawal occurs in the first five years); art. 157, 5° bis, BOI-RPPM-RCM-40-50-30 §§ 30, 140-190: income of unlisted securities (taxFavouredAccountUnlistedIncome) is exempt only up to 10 % of their value in the plan (taxFavouredAccountUnlistedValue), the excess is taxable",
    -- f29 correction (2026-11-26): the cap on income of unlisted securities. BOI-RPPM-RCM-40-50-30 (version of
    -- 26/10/2026, bofip.impots.gouv.fr/bofip/1560-PGP.html, fetched 2026-11-26; Légifrance refused the article page, 403):
    -- § 30 the exemption "est limitée à 10 % du montant de ces placements" (CGI art. 157, 5° bis); § 140 "La limite de
    -- 10 % s'apprécie annuellement d'après le rapport entre le produit des titres non cotés" and their value; § 160
    -- "la valeur de souscription ou à la valeur d'acquisition des titres"; § 190 the taxable amount is "la différence
    -- entre le montant de ces produits et 10 % de la valeur d'inscription". Unlisted income stated without a value is
    -- taxable in full (no relief by default). § 170 (time-weighted value for titles bought or sold in the year) and
    -- the exceptions of § 150 (cooperative shares) are for the caller to reflect in the value given.
    taxable := fun h _ =>
      let acc := min (pos (TaxKernel.K.«taxFavouredAccountIncome».int h)) (pos (TaxKernel.K.«dividends».int h))
      let unl := min acc (pos (TaxKernel.K.«taxFavouredAccountUnlistedIncome».int h))
      let over := pos (unl - divR .down (1000 * pos (TaxKernel.K.«taxFavouredAccountUnlistedValue».int h)) BP)
      0 - (acc - over), acts := [.add TaxKernel.K.«dividends» .income] },
  -- PEA withdrawal (BL-FR-05). CGI art. 150-0 A II 2 a (france-law HEAD): the net gain realised since the opening is
  -- taxable "en cas de retrait de titres ou de liquidités ou de rachat avant l'expiration de la cinquième année";
  -- art. 157 5° bis: after that the products and gains of the plan are exempt from income tax. CSS art. L. 136-7 II 5°
  -- (the net gain on a withdrawal or the closing of a PEA bears the contribution) and L. 136-8 I 2° (DILA LEGI,
  -- version of 27 June 2026, income 2026: "10,6 %" for the contributions of L. 136-6 and L. 136-7; the 9,2 % list of
  -- IV does not name the 5° of II): with the CRDS 0,5 % and the prélèvement de solidarité 7,5 %, 18,6 % (17,2 % for
  -- 2025). Inputs: `taxFavouredAccountWithdrawalGain` (net gain in the sums withdrawn) and `taxFavouredAccountYears`
  -- (age of the plan in whole years; absent = five or more). The historic rates of gains accrued before 2018 are
  -- not applied.
  { key := TaxKernel.K.«taxFavouredAccountWithdrawalGain», who := .household, name := "PEA: retrait avant cinq ans (gain imposable)",
    statute := "CGI art. 150-0 A II 2 a, art. 200 A 5: the net gain of a withdrawal before the end of the fifth year is taxed as a securities gain (12,8 % or the scale) with the social levies",
    taxable := fun h _ => if TaxKernel.K.«taxFavouredAccountYears».has h && TaxKernel.K.«taxFavouredAccountYears».int h < 5 then pos (TaxKernel.K.«taxFavouredAccountWithdrawalGain».int h) else 0,
    acts := [.add TaxKernel.K.«capitalGains» .income] },
  { key := TaxKernel.K.«taxFavouredAccountWithdrawalGain», who := .household, name := "PEA: prélèvements sociaux sur le gain du retrait après cinq ans",
    statute := "CGI art. 157 5° bis (gain exempt from income tax after five years); CSS art. L. 136-7 II 5°, L. 136-8 I 2° (10,6 % for income 2026), ordonnance 96-50 art. 16, 19 (0,5 %), CGI art. 235 ter (7,5 %): 18,6 % in 2026, 17,2 % in 2025",
    taxable := fun h _ => if TaxKernel.K.«taxFavouredAccountYears».has h && TaxKernel.K.«taxFavouredAccountYears».int h < 5 then 0 else pos (TaxKernel.K.«taxFavouredAccountWithdrawalGain».int h),
    acts := [.levy .pit .entity .social "Prélèvements sociaux sur le gain du PEA" (if pass ≥ 48060 then 1860 else 1720)] } ]

/-- micro-social rate by activity (bp) -/
def frSocial (bnc : Int) (a : Json) : Int :=
  if TaxKernel.K.«businessActivity».str a == "goods" then 1230 else if TaxKernel.K.«businessActivity».str a == "profession" then bnc else 2120

def frMicroSocial (pass bnc : Int) : Rule :=
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Cotisations micro-sociales sur le chiffre d'affaires",
    statute := "CSS art. L613-7, D613-4 (12,3 % ventes, 21,2 % prestations BIC, 24,6 % BNC en 2025 et 25,6 % en 2026); L133-10: nearest EUR, half EUR upward; annual receipt aggregate convention, declaration-period receipts not supplied",
    -- CSS L.133-10, both years: «arrondi à l'euro le plus proche»;
    -- «La fraction d'euro égale à 0,50 est comptée pour 1».
    -- L.613-7 / D.613-4: actual receipts, before the income-tax allowance.
    taxable := fun a _ => if frMicro a (frLim pass a) then divR .halfUp (pos (TaxKernel.K.«businessRevenue».int a) * frSocial bnc a) BP else 0,
    acts := [.levy .sscSelf .entity .social "Cotisations micro-sociales" 10000] }

/-- CSSL136-3 I(1°)-(2°): BIC products less charges and ordinary BNC
« recettes ... diminué du montant des dépenses ... pour l'acquisition de ces recettes ».
A supplied selfEmployment amount is additional net profit before own contributions
only with the activity's explicit nonoverlap flag; a taxable return-box amount
alone does not establish that social base. Official dated sources/hashes:
ownfr/goods_real_sources.md and ownfrb/SOURCES.md (2025 and2026). -/
def frRealActivityProfit (a : Json) : Int :=
  if TaxKernel.K.«frIndependentRealProfit».has a then (frDirectRealProfit? a).getD 0 else
  let activity := TaxKernel.K.«businessActivity».str a
  -- CSS L.136-3 I(1°)-(2°), IV; L.613-7: an ordinary real-regime
  -- assessment requires an explicit statutory-regime declaration.
  -- A malformed JSON value does not establish exclusion from micro-social.
  -- Sources/versions: ownfr/professional_csg_sources.md (2025 and2026).
  if (a.getObjValAs? Bool "simplifiedRegime").toOption == some false &&
      (activity == "services" || activity == "goods" || activity == "profession") then
    let netKey := if activity == "goods" then "frGoodsSelfEmploymentDistinct"
                  else if activity == "profession" then "frProfessionSelfEmploymentDistinct"
                  else "frServiceSelfEmploymentDistinct"
    let additional := if flag a netKey then pos (TaxKernel.K.«selfEmployment».int a) else 0
    -- CSSL136-3 I(1°): explicitly net BIC profit already includes necessary costs.
    -- Unmatched nonzero costs require receipts; missing classification is unassessed.
    if !TaxKernel.K.«businessRevenue».has a then
      if !TaxKernel.K.«businessCosts».has a || TaxKernel.K.«businessCosts».int a == 0 then additional else 0
    else if TaxKernel.K.«businessCosts».has a then
      pos (TaxKernel.K.«businessRevenue».int a - TaxKernel.K.«businessCosts».int a + additional)
    else 0
  else 0

/-- Preserve the BIC-only helper for existing callers. -/
def frRealBicProfit (a : Json) : Int :=
  if TaxKernel.K.«businessActivity».str a == "profession" then 0 else frRealActivityProfit a

/-- Common ordinary activity base; CSSL136-3 I(1°)-(2°),III. -/
def frRealServiceProfit (a : Json) : Int := frRealActivityProfit a

/-- L131-6/L632-1 and D621-3: this pension/insurance tariff requires L631-1
coverage, expressly asserted for a professional activity. Affiliation to a
professional section is not inferred from a BNC income-tax return box. -/
def frRealL6311Profit (a : Json) : Int :=
  let activity := TaxKernel.K.«businessActivity».str a
  if activity == "goods" || activity == "services" ||
      (activity == "profession" && TaxKernel.K.«frProfessionL6311».bool a) then frRealActivityProfit a
  else 0

/-- CSS L. 136-3 I(1°) covers ordinary BIC products less necessary costs, excluding
long-term gains and specified exceptional deductions; III: « abattement de 26 % ».
CSS D. 136-5 I-II sets « 1,76 % » and « 130 % » of PASS as the abatement bounds.
CSS L. 136-8 I(1°): « 9,2 % » activity CSG. The supplied BIC trade/service receipts and
costs must describe ordinary non-agricultural activity before own contributions;
unknown regime or missing costs are not assessed by this rule. -/
def frRealServiceCsg (pass : Int) : Rule :=
  { key := TaxKernel.K.«businessRevenue», otherKeys := ["selfEmployment", "frIndependentRealProfit"], who := .adult, name := "CSG sur revenu d'activité indépendante",
    statute := "CSS L. 136-3 I(1°)-(2°), III; D. 136-5 I-II; L. 136-8 I(1°); L. 133-10; ordinary non-agricultural BIC or BNC activity, real regime, gross activity base before own contributions",
    taxable := fun a _ => frRealServiceProfit a,
    acts := [.realActivityLevy pass 920] }

/-- Ordonnance n° 96-50 art. 14 I places the activity contribution under CSS
L. 136-1-1 to L. 136-4 conditions; art. 19: « 0,5 % ». The taxable
base and explicit real-BIC input conditions match the CSG activity rule. -/
def frRealServiceCrds (pass : Int) : Rule :=
  { key := TaxKernel.K.«businessRevenue», otherKeys := ["selfEmployment", "frIndependentRealProfit"], who := .adult, name := "CRDS sur revenu d’activité indépendante",
    statute := "Ordonnance n° 96-50 arts. 14 I, 19; CSS L. 136-3 I(1°)-(2°), III; D. 136-5 I-II; L. 133-10; ordinary non-agricultural BIC or BNC activity, real regime, gross activity base before own contributions",
    taxable := fun a _ => frRealServiceProfit a,
    acts := [.realActivityLevy pass 50] }

/-- Ordinary full-year active BIC trade/services, real regime, positive profit before own contributions.
CSS D.633-2/3 and D.635-7; decree 2024-688 art.6: « à compter du 1er janvier 2025 ».
The explicit real-regime/BIC contract covers receipts/costs or declared net profit; part-year affiliation,
family helpers, RSA/prime-activité exceptions and contribution relief are outside this path. -/
def frRealServicePensions (pass minimumCents : Int) : List Rule := [
  { key := TaxKernel.K.«businessRevenue», otherKeys := ["selfEmployment", "frIndependentRealProfit"], who := .adult, name := "Retraite de base sur activité indépendante",
    statute := "CSS L.131-6 I; L.136-3 I(1°)-(2°), III; D.136-5; D.633-2; D.633-3 I-II; L.133-10; decree 2024-688 art.6, periods from 2025; ordinary full-year active real-regime L631-1 activity, no contribution relief",
    taxable := fun a _ => frRealL6311Profit a,
    acts := [.realActivityPension pass minimumCents false] },
  { key := TaxKernel.K.«businessRevenue», otherKeys := ["selfEmployment", "frIndependentRealProfit"], who := .adult, name := "Retraite complémentaire sur activité indépendante",
    statute := "CSS L.131-6 I; L.136-3 I(1°)-(2°), III; D.136-5; D.635-7(1°)-(2°); L.133-10; decree 2024-688 art.6, periods from 2025; ordinary full-year real-regime L631-1 activity, no contribution relief",
    taxable := fun a _ => frRealL6311Profit a,
    acts := [.realActivityPension pass 0 true] } ]

/-- CSSL621-1/L621-3I,D621-1/D621-2: ordinary sickness/maternity tariff.
The established ordinary L631-1 route has this coverage; another independent
worker expressly declares the standard tariff via frIndependentStandardHealth.
Special convention-based schemes, contribution relief and partial years are not
inferred. Official2025/2026 versions and French words: ownfrb/SOURCES.md. -/
def frRealHealth (pass : Int) : Rule :=
  { key := TaxKernel.K.«businessRevenue», otherKeys := ["selfEmployment", "frIndependentRealProfit"],
    who := .adult, name := "Assurance maladie-maternité sur activité indépendante",
    statute := "CSS L131-6I,L136-3I/III,D136-5,L621-1,L621-3I,D621-1/D621-2(1°)-(6°); decree2024-688art6: non-agricultural periods from1January2025; ordinary standard tariff, no contribution relief, annual aggregate",
    taxable := fun a _ => if TaxKernel.K.«frIndependentStandardHealth».bool a then frRealActivityProfit a else frRealL6311Profit a,
    acts := [.realActivityHealth pass] }

/-- CSS L.613-1 (every travailleur indépendant owes the allocations familiales contribution on the
L.131-6 base) and D.613-1 1°-3° as written by decree 2024-688 (periods from 2025): nil up to 110 % of
the PASS, « Taux = [(3,10 %) / (0,3 × PSS)] × (r - 1,1 × PSS) » between 110 % and 140 %, 3,10 % from
140 %. CLEISS 2026 (régime des indépendants): 52 866 EUR / 67 284 EUR, « 0 à 3,1 % », « 3,1 % ».
Ordinary full-year real-regime activity, no contribution relief. -/
def frRealFamily (pass : Int) : Rule :=
  { key := TaxKernel.K.«businessRevenue», otherKeys := ["selfEmployment", "frIndependentRealProfit"],
    who := .adult, name := "Allocations familiales sur activité indépendante",
    statute := "CSS L.613-1; D.613-1 1°-3° (decree 2024-688 art.6, periods from 2025): nil to 110 % PASS, progressive to 3,10 % at 140 % PASS; base L.131-6 I, L.136-3 I/III, D.136-5; L.133-10; ordinary full-year real-regime activity, no contribution relief",
    taxable := fun a _ => frRealActivityProfit a,
    acts := [.realActivityFamily pass] }

/-- CSS D.621-3 I (both versions spanning 2025/2026), D.632-1 and D.632-2.
Ordinary full-year active BIC trade/services use the same express real-regime base contract
as the pension rules. Rates/floors/caps verified from official DILA XML;
SOURCES.md in ownfrb records dated URLs, hashes and operative French text. -/
def frRealServiceInsurance (pass : Int) : List Rule := [
  { key := TaxKernel.K.«businessRevenue», otherKeys := ["selfEmployment", "frIndependentRealProfit"], who := .adult, name := "Indemnités journalières sur activité indépendante",
    statute := "CSS L.131-6 I; L.136-3 I(1°)-(2°), III; D.136-5; L.621-2; D.621-3 I; L.133-10; ordinary full-year real-regime L631-1 activity, no contribution relief; 2025/2026",
    taxable := fun a _ => frRealL6311Profit a,
    acts := [.realActivityInsurance pass 4000 5 50] }, -- D.621-3 I: «40 %», «cinq fois», «0,50 %».
  { key := TaxKernel.K.«businessRevenue», otherKeys := ["selfEmployment", "frIndependentRealProfit"], who := .adult, name := "Invalidité-décès sur activité indépendante",
    statute := "CSS L.131-6 I; L.136-3 I(1°)-(2°), III; D.136-5; L.632-1; D.632-1; D.632-2; L.133-10; ordinary full-year real-regime L631-1 activity, no contribution relief; 2025/2026",
    taxable := fun a _ => frRealL6311Profit a,
    acts := [.realActivityInsurance pass 1150 1 130] } ] -- D.632-1/2: «11,5 %», one PASS, «1,3 %».

/-- CSS L. 136-8 II 2° « 8,3 % », III « 3,8 % », III bis « 6,6 % »;
III's two-year rule holds the reduced rate when either of the two reference
incomes is at or below the indexed middle threshold. CNAV 2024/35 published
mainland one-share 2025 thresholds « 12 817 € », « 16 755 € », « 26 004 € »;
CNAV 2025/35 published 2026 « 13 048 € », « 17 057 € », « 26 472 € ».
Ordonnance 96-50 arts. 14/19: « 0,5 % » CRDS; CSS L. 137-41 I: « 0,3 % »
Casa, excluded by II when either reference income is at or below the middle threshold.
Combined basis-point rates below are 3.8 + 0.5 = 4.3 %, 6.6 + 0.5 + 0.3 =
7.4 %, and 8.3 + 0.5 + 0.3 = 9.1 %. Explicit prior-year RFRs, one tax share,
mainland tax residence and French mandatory health insurance are required.
The adult's pension is ordinary retirement pension before withholding. -/
def frPensionSocialRate (year : Int) (h : Json) : Int :=
  let recentKey := if year == 2025 then "rfr2023" else "rfr2024"
  let earlierKey := if year == 2025 then "rfr2022" else "rfr2023"
  if ((TaxKernel.K.«adults».arr h).toList).length != 1 || TaxKernel.K.«frPensionTaxShares».int h != 1 ||
      !TaxKernel.K.«frPensionMainlandResidence».bool h || !TaxKernel.K.«frPensionFrenchInsurance».bool h ||
      !TaxKernel.K.«frPensionOrdinaryRetirement».bool h || !has h recentKey || !has h earlierKey then 0 else
  let recent := num h recentKey
  let earlier := num h earlierKey
  let exempt := if year == 2025 then 12817 else 13048
  let reduced := if year == 2025 then 16755 else 17057
  let normal := if year == 2025 then 26004 else 26472
  if recent <= exempt then 0
  else if recent <= reduced || earlier <= reduced then 430
  else if recent < normal then 740
  else 910

def frPensionSocialRule (year rateBp : Int) : Rule :=
  { key := TaxKernel.K.«pension», who := .adult, name := "Prélèvements sociaux sur pension de retraite",
    statute := "CSS L. 136-8 II 2°, III, III bis, III ter; ordonnance 96-50 arts. 14 I, 19; CSS L. 137-41; CNAV year-specific one-share mainland RFR thresholds; French mandatory health coverage, ordinary retirement pension",
    taxable := fun a h => if frPensionSocialRate year h == rateBp then pos (TaxKernel.K.«pension».int a) else 0,
    acts := [.pensionSocial rateBp] }

def frPensionSocialRules (year : Int) : List Rule :=
  [frPensionSocialRule year 430, frPensionSocialRule year 740, frPensionSocialRule year 910]

/-- Purchased company car, five years old or less; explicit legacy-placement flag
selects the earlier annual forfait. Full-year2025 inputs default to the January
cohort; otherwise the ordinary route retains the post-February cohort.
BOI-RSA-BASE-20-20 II-C-1-b §240 prorates the annual forfait by actual availability
months. This period correction covers ordinary non-electric cars; existing electric
valuation and annual cap are retained outside this period-specific calculation. -/
def frCar (year evCap : Int) : Rule :=
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Avantage en nature véhicule (évaluation forfaitaire)",
    statute := "CGI art. 82; CSS art. L242-1; arrêté du 10 décembre 2002 art. 3 as amended by the arrêté du 25 février 2025 (véhicule acheté mis à disposition depuis le 1er février 2025: 15 % du coût d'achat par an, 20 % lorsque l'employeur prend en charge le carburant; véhicule électrique respectant l'éco-score: abattement de 70 % dans la limite de 4 582 EUR en 2025 et 4 641,60 EUR en 2026); vehicles over five years (10 %), leased vehicles (50 % of the annual cost) not modelled; BOI-RSA-BASE-20-20 II-C-1-b §240 and JO Senat ministerial answer05279 (5November2026): explicit companyCarLegacyPlacement for a purchased non-electric car retains9% of TTC purchase price,12% with employer-paid fuel; annual forfait prorated by actual availability months; ordinary annual input means full-year availability (legacy January rate in2025; post-transition rate in2026); an explicit cohort flag overrides that convention; missing2025new-placement period remains unassessed",
    taxable := fun a _ =>
      -- BOI-RSA-BASE-20-20 §240: legacy « 9 % », « 12 % » with fuel.
      let rate := if frCarLegacy year a then (if TaxKernel.K.«carFuelProvided».bool a then 1200 else 900)
                  else if TaxKernel.K.«carFuelProvided».bool a then 2000 else 1500
      let v := bp (TaxKernel.K.«companyCarListPrice».int a) rate
      if TaxKernel.K.«carFuelType».str a == "electric" then v - min (bp v 7000) evCap else
      match frCarMonths? year a with
      | none => 0
      | some months =>
        -- BOI-RSA-BASE-20-20 §240: annual amount * actual months / 12.
        -- Retain tariff fractions through proration; whole-EUR wage input at the boundary.
        divR .halfUp (pos (TaxKernel.K.«companyCarListPrice».int a) * rate * months) (BP * 12),
    acts := [.add TaxKernel.K.«wages» .income] }

-- January2025 SMIC: décret2024-951 art.1 « 11,88 euros » (1188 cents); D.633-2 « 450 fois ».
def rules25 : List Rule := (frRules 47100 2460).filter (fun r => !(r.key == TaxKernel.K.«businessRevenue» && r.acts.isEmpty)) ++ [frMicroSocial 47100 2460, frRealServiceCsg 47100, frRealServiceCrds 47100, frCar 2025 4582] ++ frPensionSocialRules 2025 ++ frRealServicePensions 47100 (450 * 1188) ++ frRealServiceInsurance 47100 ++ [frRealHealth 47100, frRealFamily 47100]
/-- 2026 non-regulated liberal micro-social rate: Service-Public F36232, verified 1 January 2026:
« Le montant des cotisations sociales pour les activités libérales non réglementées est égal à 25,6 % du chiffre d'affaires. »
https://entreprendre.service-public.gouv.fr/vosdroits/F36232 (`businessActivity = profession` denotes this activity class). -/
-- CLEISS2026 publishes pension minimum base « 5 409 € » = D.633-2 450 * January SMIC1202 cents.
def rules26 : List Rule := (frRules 48060 2560).filter (fun r => !(r.key == TaxKernel.K.«businessRevenue» && r.acts.isEmpty)) ++ [frMicroSocial 48060 2560, frRealServiceCsg 48060, frRealServiceCrds 48060, frCar 2026 4641] ++ frPensionSocialRules 2026 ++ frRealServicePensions 48060 (450 * 1202) ++ frRealServiceInsurance 48060 ++ [frRealHealth 48060, frRealFamily 48060]

def disp25 : List DispRule := [
  { key := TaxKernel.K.«acquiredBy», name := "Prix d'acquisition d'un bien reçu par donation ou succession",
    statute := "CGI art. 150-0 D 1 (valeur retenue pour les droits de mutation à titre gratuit), art. 150 VB I (immeubles)",
    rw := basisRw true true true },
  { key := TaxKernel.K.«donatedToCharity», name := "Don d'un bien à un organisme d'intérêt général",
    statute := "CGI art. 200 1 (réduction de 66 % dans la limite de 20 % du revenu imposable; le don n'est pas une cession)",
    rw := charityRw true true } ]

def disp26 : List DispRule := disp25

/-! Value of a home that was the deceased's principal residence and was occupied by a qualifying survivor at death. -/
def transfer25 : List TransferRule := [
  { key := TaxKernel.K.«qualifyingHomeValue», name := "Inherited principal residence valuation",
    statute := "CGI art. 764 bis, BOI-ENR-DMTG-10-40-10-30 (version in force from 12 September 2012 to today), https://bofip.impots.gouv.fr/bofip/1774-PGP.html/identifiant%3DBOI-ENR-DMTG-10-40-10-30-20120912 (20 percent reduction in inherited home value when a qualifying survivor occupies the deceased's principal residence at death)",
    rw := fun _ xs => xs.map (fun j =>
      let home := min (pos (TaxKernel.K.«qualifyingHomeValue».int j)) (pos (TaxKernel.K.«value».int j))
      let cut := if TaxKernel.K.«kind».str j == "inheritance" then home * 20 / 100 else 0
      let j' := if cut == 0 then j else TaxKernel.K.«value».setInt j (TaxKernel.K.«value».int j - cut)
      if cut > 0 && TaxKernel.K.«assessed».has j then TaxKernel.K.«assessed».setInt j' (pos (TaxKernel.K.«assessed».int j - cut)) else j') } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)

end FrGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : FrGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : FrGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : FrGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : FrGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : FrGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : FrGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard FrGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard FrGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (FrGlobal.HouseholdConcepts.arr (FrGlobal.HouseholdConcepts.hhJ (FrGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (FrGlobal.HouseholdConcepts.num a "selfEmployment", FrGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (FrGlobal.HouseholdConcepts.arr (FrGlobal.HouseholdConcepts.hhJ (FrGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (FrGlobal.HouseholdConcepts.num a "selfEmployment", FrGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (FrGlobal.HouseholdConcepts.arr (FrGlobal.HouseholdConcepts.hhJ (FrGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (FrGlobal.HouseholdConcepts.num a "selfEmployment", FrGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end

-- provenance: property (L057 reviewer D14: the typed key test agrees with the name test it replaced on every rule of the lists the code runs on)
#guard (FrGlobal.HouseholdConcepts.frRules 47100 2460 ++ FrGlobal.HouseholdConcepts.frRules 48060 2560).all fun r => (r.key == TaxKernel.K.«businessRevenue») == (r.key.name == "businessRevenue")

-- O2DHouseholdPins: exact-value tests for the 2026 self-employed contribution helpers (PASS 2026 = 48 060 €, CLEISS 2026;
-- base in cents, results in euros unless stated; divR .halfUp = round half up).
-- provenance: statute (CSS D. 621-2 1°: « inférieur à 20 % ... le taux est nul »; base 5 000 € < 9 612 € = 20 % PASS -> 0)
#guard FrGlobal.HouseholdConcepts.frHealthAmount 48060 500000 == 0
-- provenance: statute (CSS D. 621-2 2°: 0 % at 20 % PASS to 1,5 % at 40 %; 15 000 € = 31,2108 % PASS; rate = 150 × 11,2108/20 = 84,0824 bp; 15 000 × 0,840824 % = 126,12 -> 126)
#guard FrGlobal.HouseholdConcepts.frHealthAmount 48060 1500000 == 126
-- provenance: statute (CSS D. 621-2 3°: 1,5 % at 40 % to 4 % at 60 %; 23 456,78 € = 48,8073 % PASS; rate = 150 + 250 × 8,8073/20 = 260,091 bp; 23 456,78 × 2,60091 % = 610,09 -> 610)
#guard FrGlobal.HouseholdConcepts.frHealthAmount 48060 2345678 == 610
-- provenance: statute (CSS D. 621-2 4°: 4 % at 60 % to 6,5 % at 110 %; 40 123,45 € = 83,4862 % PASS; rate = 400 + 250 × 23,4862/50 = 517,431 bp; 40 123,45 × 5,17431 % = 2 076,11 -> 2 076)
#guard FrGlobal.HouseholdConcepts.frHealthAmount 48060 4012345 == 2076
-- provenance: statute (CSS D. 621-2 5°: 6,5 % at 110 % to 7,7 % at 200 %; 76 543,21 € = 159,266 % PASS; rate = 650 + 120 × 49,266/90 = 715,688 bp; 76 543,21 × 7,15688 % = 5 478,08 -> 5 478)
#guard FrGlobal.HouseholdConcepts.frHealthAmount 48060 7654321 == 5478
-- provenance: statute (CSS D. 621-2 6°: 7,7 % at 200 % to 8,5 % at 300 %; 123 456,78 € = 256,880 % PASS; rate = 770 + 80 × 56,880/100 = 815,504 bp; 123 456,78 × 8,15504 % = 10 067,95 -> 10 068)
#guard FrGlobal.HouseholdConcepts.frHealthAmount 48060 12345678 == 10068
-- provenance: statute (CSS D. 621-1: « 8,50 % » up to « trois fois » PASS = 144 180 €, « 6,5 % » above; 176 543,21 €: 144 180 × 8,5 % = 12 255,30 + 32 363,21 × 6,5 % = 2 103,61; total 14 358,91 -> 14 359)
#guard FrGlobal.HouseholdConcepts.frHealthAmount 48060 17654321 == 14359
-- provenance: statute (CSS D. 136-5: abatement floor « 1,76 % » PASS = 845,856 € -> 84 586 cents; 26 % of 2 000 € = 520 € is below it; base = 200 000 - 84 586 = 115 414 cents)
#guard FrGlobal.HouseholdConcepts.frRealBaseCents 48060 2000 == 115414
-- provenance: statute (CSS L. 136-3 III « abattement de 26 % »: 123 457 € × 26 % = 32 098,82 € between the floor and the cap; base = 12 345 700 - 3 209 882 = 9 135 818 cents)
#guard FrGlobal.HouseholdConcepts.frRealBaseCents 48060 123457 == 9135818
-- provenance: statute (CSS D. 136-5: abatement cap « 130 % » PASS = 62 478 €; 300 000 € × 26 % = 78 000 € capped; base = 30 000 000 - 6 247 800 = 23 752 200 cents)
#guard FrGlobal.HouseholdConcepts.frRealBaseCents 48060 300000 == 23752200
-- provenance: statute (CSS D. 613-1: « Nul » up to 110 % PASS = 52 866 €; 50 000 € -> 0)
#guard FrGlobal.HouseholdConcepts.frFamilyAmt 48060 5000000 == 0
-- provenance: statute (CSS D. 613-1: [(3,10 %)/(0,3 × PSS)] × (r - 1,1 × PSS); 60 000 € × 3,1 % × (60 000 - 52 866)/14 418 = 1 860 × 0,494798 = 920,32 -> 920)
#guard FrGlobal.HouseholdConcepts.frFamilyAmt 48060 6000000 == 920
-- provenance: statute (CSS D. 613-1: « Egal à 3,10 % » from 140 % PASS = 67 284 €; 80 000 € × 3,1 % = 2 480)
#guard FrGlobal.HouseholdConcepts.frFamilyAmt 48060 8000000 == 2480
-- provenance: statute (CSS D. 621-3 I minimum 40 % PASS = 19 224 € -> 1 922 400 cents; cap 5 PASS = 240 300 € -> 24 030 000 cents; in-between bases unchanged)
#guard FrGlobal.HouseholdConcepts.frInsuranceAssessed 48060 4000 5 1000000 == 1922400
#guard FrGlobal.HouseholdConcepts.frInsuranceAssessed 48060 4000 5 5000000 == 5000000
#guard FrGlobal.HouseholdConcepts.frInsuranceAssessed 48060 4000 5 30000000 == 24030000
-- provenance: statute (CSS D. 632-1/2: minimum 11,5 % PASS = 5 526,90 € -> 552 690 cents; cap 1 PASS -> 4 806 000 cents)
#guard FrGlobal.HouseholdConcepts.frInsuranceAssessed 48060 1150 1 300000 == 552690
#guard FrGlobal.HouseholdConcepts.frInsuranceAssessed 48060 1150 1 2000000 == 2000000
#guard FrGlobal.HouseholdConcepts.frInsuranceAssessed 48060 1150 1 6000000 == 4806000
-- provenance: statute (CSS D. 633-3: 17,15 % up to PASS plus 0,72 % on all; 30 000 €: 3 000 000 × 1 787 = 5 361 000 000; 60 000 €: 4 806 000 × 1 715 + 6 000 000 × 72 = 8 674 290 000)
#guard FrGlobal.HouseholdConcepts.frPensionNumerator 48060 3000000 false == 5361000000
#guard FrGlobal.HouseholdConcepts.frPensionNumerator 48060 6000000 false == 8674290000
-- provenance: statute (CSS D. 635-7: 8,1 % to 1 PASS, 9,1 % to 4 PASS; 30 000 €: 3 000 000 × 810 = 2 430 000 000; 250 000 €: 4 806 000 × 810 + 14 418 000 × 910 = 17 013 240 000)
#guard FrGlobal.HouseholdConcepts.frPensionNumerator 48060 3000000 true == 2430000000
#guard FrGlobal.HouseholdConcepts.frPensionNumerator 48060 25000000 true == 17013240000
-- provenance: statute (CT R. 1234-2: 1/4 month per year to 10 years, 1/3 beyond; 3 000 € × 120/48 = 7 500 € + 3 000 × 30/36 = 2 500 €; 10 000 € -> 1 000 000 cents)
#guard FrGlobal.HouseholdConcepts.frTermLegalCents 300000 150 == 1000000
-- provenance: statute (CT R. 1234-2: 5 years: 2 500 € × 60/48 = 3 125 € -> 312 500 cents)
#guard FrGlobal.HouseholdConcepts.frTermLegalCents 250000 60 == 312500
-- provenance: statute (CGI 80 duodecies 1 3°: payment 100 000 €, prior 30 000 €: max(2 × 30 000, 50 000) = 60 000 < 6 PASS = 288 360 € -> exempt 60 000 €)
#guard FrGlobal.HouseholdConcepts.frTermExPit 10000000 2000000 48060 3000000 == 6000000
-- provenance: statute (CGI 80 duodecies 1 3°: payment 500 000 €: half 250 000 € < 6 PASS 288 360 € -> 250 000 €)
#guard FrGlobal.HouseholdConcepts.frTermExPit 50000000 2000000 48060 3000000 == 25000000
-- provenance: statute (CGI 80 duodecies: payment 1 000 000 €: half 500 000 € capped at 6 PASS = 288 360 € -> 28 836 000 cents)
#guard FrGlobal.HouseholdConcepts.frTermExPit 100000000 2000000 48060 3000000 == 28836000
-- provenance: statute (CGI 80 duodecies: the exempt part never exceeds the payment; payment 15 000 €, legal minimum 20 000 € -> 15 000 €)
#guard FrGlobal.HouseholdConcepts.frTermExPit 1500000 2000000 48060 0 == 1500000
-- provenance: statute (CGI 154 quinquies I: « 3,8 points » for CSG 3,8 %, « 4,2 points » for 6,6 %, « 5,9 points » for 8,3 %; the model keys the total pension rate CSG + CRDS 0,5 % (+ CASA 0,3 %): 430, 740, 910 bp)
#guard FrGlobal.HouseholdConcepts.frPensionCsgDedBp 430 == 380
#guard FrGlobal.HouseholdConcepts.frPensionCsgDedBp 740 == 420
#guard FrGlobal.HouseholdConcepts.frPensionCsgDedBp 910 == 590
-- provenance: statute (CSS R. 613-17 prorata: 48 060 × 100/365 = 13 167,12 -> 13 167)
#guard (match Lean.Json.parse "{\"frAffiliationDays\":100}" with
  | .ok j => FrGlobal.HouseholdConcepts.frAffPass j 48060 == 13167
  | .error _ => false)
-- provenance: statute (CSS R. 613-17: a full year leaves the PASS unchanged)
#guard (match Lean.Json.parse "{}" with
  | .ok j => FrGlobal.HouseholdConcepts.frAffPass j 48060 == 48060
  | .error _ => false)
