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

namespace NlGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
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
  /-- Supplementary current wages in cents; preserves wagesExact for income tax. -/
  | addWagesCents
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

def runAct (m : GlobalModel) (args : List String) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :=
  let g := st.g
  let h := hhJ g
  let ai := if r.who == .adult then i else 0
  match a with
  | .add field hd =>
    let g' := withHh g (if r.who == .child && adultFields.contains field then addTo h 0 field x else addTo h ai field x)
    { st with g := g', out := st.out ++ delta m args g g' hd r.name r.statute x }
  | .addWagesCents =>
    let h' := mapIdx h "adults" ai (fun p =>
      let previous := match p.getObjValD TaxKernel.K.«wagesExact».name with
        | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
        | _ => TaxKernel.K.«wages».int p * 100
      let total := previous + x
      (TaxKernel.K.«wages».setInt p (numToInt ⟨total, 2⟩)).setObjVal! TaxKernel.K.«wagesExact».name (.num ⟨total, 2⟩))
    let g' := withHh g h'
    -- Global charge bases/social tables use whole euros; the PIT wage base
    -- retains the exact cents rather than rounding the statutory allowance.
    { st with g := g', out := st.out ++ delta m args g g' .income r.name r.statute (numToInt ⟨x, 2⟩) }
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

def runRule (m : GlobalModel) (args : List String) (h0 : Json) (st : St) (r : Rule) : St :=
  (people r h0).foldl (fun st (i, p) =>
    if !has p r.key then st else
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
  rs.any (fun r => (people r h).any (fun (_, p) => has p r.key)) || ds.any (fun r => (dispOf g).any (fun d => has d r.key))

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

def wrap (rs : List Rule) (ds : List DispRule) (m : GlobalModel) : GlobalModel :=
  if rs.isEmpty && ds.isEmpty then m else { m with families := m.families ++ [family m rs ds] }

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

end NlGlobal.HouseholdConcepts

namespace NlGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Netherlands (Wet IB 2001, Wet LB 1964; wetten.overheid.nl) -/

/-! Own-company Box 2 component, national Netherlands. Wet IB 2001 art.4.12:
"het gezamenlijke bedrag" of regular benefits and disposal benefits; art.4.19:
"overdrachtsprijs verminderd met de verkrijgingsprijs"; art.4.47 treats a negative
annual total as a Box 2 loss. Current-year aggregation only; loss carry is not computed.
The registered dividend amount is gross before tax; deductible regular costs,
personal deductions and allocation between partners are not supplied by these keys.
Art.2.12, 2025: "€ 67.804", "€ 16.611", "24,5%" / "31%";
2026: "€ 68.843", "€ 16.866", "24,5%" / "31%". Each first-band floor reproduces
that year's printed fixed base at this whole-euro output precision.
https://wetten.overheid.nl/BWBR0011353/2025-07-01
https://wetten.overheid.nl/BWBR0011353/2026-01-01 -/
def ownCompanyBox2Total (a : Json) : Int :=
  if TaxKernel.K.«ownCompanyStakeBp».has a && TaxKernel.K.«ownCompanyStakeBp».int a < 500 then 0
  else pos (pos (TaxKernel.K.«ownCompanyDividends».int a) + TaxKernel.K.«ownCompanyShareGain».int a +
    TaxKernel.K.«ownCompanyLiquidationGain».int a)

/-- Full-time/full-year ordinary current old-age and post-retirement partner
premium allowance, cents. WetLB18a(1): "ten hoogste 30% van de pensioengrondslag".
2025 art18a(3): "De franchise ... bedraagt € 18.475";
2026 Stcrt2025,40487 artII(C): "‘€ 18.475’ vervangen door ‘€ 19.172’".
2025/2026 art18ga(1): "ten hoogste een bedrag van € 137.800".
2026 indexed-publication explanation: "Het bedrag blijft dan ook € 137.800 in 2026".
Official datedXML/publication URLs, hashes and original words: ownnl/X2f4f604d_law.json.
Part-time factors, catch-up/transitional accrual and separately permitted costs
require a different profile and are not calculated by this allowance. -/
def ordinaryPensionAllowanceCents (year pay : Int) : Int :=
  let franchise := if year == 2026 then 1917200 else 1847500
  30 * pos (min (pos pay) 13780000 - franchise) / 100

/-- Explicit ordinary current-service funded third-party old-age and post-retirement
partner right, full time/full year, no other premiums consuming room, carry room,
transition, special compensation, earlier rights, separate risk or administration
costs. All other WetLB18/18a/19a qualification conditions are declared satisfied;
annual pensionable pay must be supplied and is never inferred from funding.
WetLB11(1)(c): "volgens de in of krachtens hoofdstuk IIB gestelde normeringen en
beperkingen";18a(1): "ten hoogste 30% van de pensioengrondslag".
2025/2026 dated official text and indexed figures: ownnl/Xb9684c01_law.json. -/
def pensionOrdinaryThirdPartyProfile (a : Json) : Bool :=
  TaxKernel.K.«pensionOrdinaryFullYearFullTimeThirdPartyRight».bool a && TaxKernel.K.«pensionableAnnualPay».has a

/-- Explicit contemporaneous allocation: only the allowable part is funded as
qualifying pension; the balance is separately recognised current cash pay.
No other contributions consume this allowance. WetLB10(1): "al hetgeen uit een
 dienstbetrekking ... wordt genoten". This does not value an existing pension
right becoming nonconforming under art19b(1), which concerns former pay.
An already collectible wage classification takes precedence under art13a(1)(b).
Both supported years require an explicit pensionableAnnualPay for the cash-split
profile. A declared fresh nonqualifying third-party right is valued separately
below under WetLB10(2)/UR3.12. Unclassified funding retains its diagnostic. -/
def pensionCashWagesCents (a h : Json) : Int :=
  -- Canonical household default is2025; dated later-year routes supply year.
  -- WetLB18a/18ga: apply that assessment year's ordinary premium ceiling.
  let year := if TaxKernel.K.«year».has h then TaxKernel.K.«year».int h else 2025
  let cents := fun k => match a.getObjValD k with
    | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
    | _ => (0 : Int)
  if TaxKernel.K.«_pensionCashWagesIncluded».bool a then 0
  else if !(year == 2025 || year == 2026) then 0
  else if TaxKernel.K.«pensionFundingFromCollectibleWages».bool a then
    pos (cents "employerPensionContribution")
  else if TaxKernel.K.«pensionOrdinaryFullYearFullTimeCashSplit».bool a && TaxKernel.K.«pensionableAnnualPay».has a then
    pos (cents "employerPensionContribution" - ordinaryPensionAllowanceCents year (cents "pensionableAnnualPay"))
  -- WetLB10(2),11(1)(c); UR LB2011 3.12(1), both2025/2026:
  -- "wordt gesteld op de bedragen die bij een derde worden gestort".
  -- This flag declares a NEW current-service nonqualifying funded right, no
  -- pre-existing entitlement, employee cost, transition or separate risk/cost.
  -- WetLB18(3), UR4.1: "De inspecteur beslist ... bij ... beschikking".
  -- An ordinary full-time/full-year qualifying part requires that decision
  -- and the separately administered funded amount; no automatic separation.
  -- Official dated URLs, originals and SHA256: ownnlb/X90b5426e_law.json.
  -- https://wetten.overheid.nl/BWBR0028236/2025-01-01 and /2026-01-01.
  else if TaxKernel.K.«pensionFreshNonqualifyingThirdPartyRight».bool a || pensionOrdinaryThirdPartyProfile a then
    let contribution := pos (cents "employerPensionContribution")
    let allowance := ordinaryPensionAllowanceCents year (cents "pensionableAnnualPay")
    -- WetLB11(1)(c),18/18a/18ga: the declared ordinary right within its limit
    -- remains exempt. Above the limit,18(3) requires the declared timely
    -- inspector decision/administration for a qualifying part; without it
    -- the new nonqualifying right is valued at third-party funding, UR3.12(1):
    -- "wordt gesteld op de bedragen die bij een derde worden gestort".
    -- National Netherlands, both2025/2026; ownnl/Xb9684c01_law.json.
    let qualified := if pensionOrdinaryThirdPartyProfile a && contribution <= allowance then
        contribution
      else if TaxKernel.K.«pensionInspectorSeparated».bool a && TaxKernel.K.«pensionableAnnualPay».has a then
        min (pos (cents "pensionInspectorQualifiedContribution")) allowance
      else 0
    pos (contribution - qualified)
  -- Level: National Netherlands (Rijksbelastingen).
  -- Held official law:
  --   2025 Wet LB 1964 (https://wetten.overheid.nl/BWBR0002471/2025-01-01, in force 2025-01-01,
  --     exchange/law/NL/nl_wetlb_2025_adj4.xml, SHA256 db093fd2d04a7154c1e814de49f88cdb17e2ff7e5baede06f2a701ab11c9aa4f)
  --   2026 Wet LB 1964 (https://wetten.overheid.nl/BWBR0002471/2026-01-01, in force 2026-01-01,
  --     exchange/law/NL/nl_wetlb_2026_adj4.xml, SHA256 516964643282c05b3eeb9d242dc32f3aff26744d59cb0e1aed4a51e0a83d9671;
  --     indexed by Bijstellingsregeling directe belastingen 2026, Stcrt. 2025, 40487, art. II(C))
  --   2025 UR LB 2011 (https://wetten.overheid.nl/BWBR0028236/2025-01-01, in force 2025-01-01,
  --     exchange/law/NL/nl_ur_lb_2025_adj4.xml, SHA256 0da7d15682336f97bb74395eab754ea85a446465df93fc6e4c1cda0727de6606)
  --   2026 UR LB 2011 (https://wetten.overheid.nl/BWBR0028236/2026-01-01, in force 2026-01-01,
  --     exchange/law/NL/nl_ur_lb_2026_adj4.xml, SHA256 3ed78ee01351ca7db31ab3413d7f79ced5709e8ef55271754a04aaee2b5884a5)
  --   Wfsv art. 16(1) 2025 (exchange/law/NL/age_rule_wfsv_2025-01-01.html,
  --     SHA256 59b4fa26ce46d43ba855e8a3a14124fb1a1caf2013a4aa0fce7b7c4dd54aec6c) and
  --   2026 (global/owners/NL/wfsv-2026.html, SHA256 b15ee46d10d89fe71da0793f7be60f7503841c79dcf62deed73cb9e173154c99):
  --     "het loon en de gage overeenkomstig de Wet op de loonbelasting 1964."
  -- Operative wording: Wet LB 1964 art. 10(2) ("Tot het loon behoren aanspraken om na verloop van
  --   tijd of onder een voorwaarde een of meer uitkeringen of verstrekkingen te ontvangen"),
  --   art. 11(1)(c) ("Tot het loon behoren niet: ... c. aanspraken ingevolge een pensioenregeling,
  --   een en ander volgens de in of krachtens hoofdstuk IIB gestelde normeringen en beperkingen"),
  --   art. 18(3) ("voorzover blijkt dat zij blijft binnen de in of krachtens dit hoofdstuk opgenomen
  --   begrenzingen"), art. 18a(1)-(3) ("ten hoogste 30% van de pensioengrondslag"; franchise 2025
  --   "EUR 18.475", 2026 "EUR 19.172"), art. 18ga(1) ("ten hoogste EUR 137.800" in 2025 and 2026),
  --   and UR LB 2011 art. 3.12(1) ("wordt gesteld op de bedragen die bij een derde worden gestort
  --   teneinde de aanspraken te dekken").
  -- Conditions: employerPensionContribution > 0 (modelled); pensionQualifiedExemptRight override
  --   and specific split/third-party flags (input flags); ordinary Chapter IIB 30% annual ceiling on
  --   current-service remuneration up to EUR 137,800 (modelled); past-service reserve catch-up under
  --   art. 18a(4)/(5) or transitional art. 38r without pensionQualifiedExemptRight (not modelled).
  else if !(TaxKernel.K.«pensionQualifiedExemptRight».bool a) && cents "employerPensionContribution" > 0 then
    let contribution := pos (cents "employerPensionContribution")
    let payBase := if TaxKernel.K.«pensionableAnnualPay».has a then pos (cents "pensionableAnnualPay")
      -- art. 18a (1): the room is 30 % of the pensioengrondslag, built on the pay of the year; the employer's
      -- funding is not itself pay, so it is no longer added to the base when `pensionableAnnualPay` is absent.
      else pos (cents "wages" + cents "bonus" + cents "taxableBenefits")
    pos (contribution - ordinaryPensionAllowanceCents year payBase)
  else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pensionCashWagesCents
  (Json.mkObj [("wages", toJson (8628 : Int)), ("employerPensionContribution", toJson (345140 : Int))])
  (Json.mkObj [("year", toJson (2025 : Int))]) == 34514000
#guard pensionCashWagesCents
  (Json.mkObj [("wages", toJson (19415 : Int)), ("employerPensionContribution", toJson (6471 : Int))])
  (Json.mkObj [("year", toJson (2026 : Int))]) == 639810
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pensionCashWagesCents
  (Json.mkObj [("wages", toJson (60000 : Int)), ("employerPensionContribution", toJson (8000 : Int))])
  (Json.mkObj [("year", toJson (2026 : Int))]) == 0
#guard ordinaryPensionAllowanceCents 2025 41416800 == 3579750
#guard ordinaryPensionAllowanceCents 2026 4206300 == 686730

def rules25 : List Rule := [
  -- Ordinary recognised operating profit, 2025/2026: preserve the existing
  -- business-profit base, entrepreneur conditions and exemptions. Wfsv8(1)
  -- includes "het belastbare inkomen uit werk en woning" in premium income;
  -- Zvw43(2)(b): "belastbare winst uit onderneming". Contributions follow
  -- the ordinary insured profile and each year's existing annual rates/caps.
  -- The agricultural field supplies taxable operating profit; land disposal
  -- valuation exemptions and foreign insurance exceptions need separate facts.
  -- https://wetten.overheid.nl/BWBR0017745/2025-01-01
  -- ownnl/age_rule_wfsv_2025-01-01.html SHA25659b4fa26ce46d43ba855e8a3a14124fb1a1caf2013a4aa0fce7b7c4dd54aec6c
  -- https://wetten.overheid.nl/BWBR0017745/2026-01-01
  -- owners/NL/wfsv-2026.html SHA256b15ee46d10d89fe71da0793f7be60f7503841c79dcf62deed73cb9e173154c99
  -- Zvw43 dated 2025/2026 official copies and hashes: the share-pay rule below.
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Winst uit landbouwonderneming",
    statute := "Wet IB 2001 arts.3.2,3.8,3.12; Wfsv8(1),Zvw43(2)(b): recognised ordinary agricultural operating profit in income tax and contribution bases",
    taxable := fun a _ => TaxKernel.K.«farmIncome».int a, acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Winst uit onderneming",
    statute := "Wet IB 2001 arts.3.2,3.8,3.76,3.79a; Wfsv8(1),Zvw43(2)(b): recognised operating profit after costs in income tax and contribution bases",
    -- Wet IB3.8 and3.148(2), 2025/2026: "Indien de berekening van de
    -- belastbare winst uit onderneming leidt tot een negatief bedrag".
    -- Recognised operating revenue minus eligible costs is signed profit;
    -- the existing Box1/MKB/credit/contribution calculation handles a loss.
    -- This adds no cross-year loss carry or entitlement to disallowed costs.
    -- https://wetten.overheid.nl/jci1.3:c:BWBR0011353&g=2025-07-01
    -- nl/law/ib2001_g2025.html
    -- SHA25602dd013826869b6940ec4adb7a2a330079fb5252a90d032d6578eb88be8e8f3c
    -- https://wetten.overheid.nl/BWBR0011353/2026-01-01
    -- global/y2026/research/src/nl/wetib-2.10-2026.html
    -- SHA256e51ffd0438652c4d22aa7007564693dac6c927d1ce356701fe68bf896c3a6786
    taxable := fun a _ => let r := TaxKernel.K.«businessRevenue».int a; r - TaxKernel.K.«businessCosts».int a, acts := [.add TaxKernel.K.«selfEmployment» .income] },
  -- Wet IB8.1(1)(e): "met tegenwoordige arbeid is genoten";8.11(1):
  -- "De arbeidskorting geldt ... die arbeidsinkomen geniet". Ordinary past-service
  -- pay belongs in Box1/general-credit income, outside current-work income.
  -- Wfsv8(1): "belastbare inkomen uit werk en woning";16(2)(a): "Tot het loon
  -- behoren niet ... hetgeen uit een vroegere dienstbetrekking ... wordt genoten".
  -- This input declares ordinary cash, not employee-insurance benefits, wachtgeld,
  -- current-service pay or an election. Explicit existing payment inputs prevail.
  -- Original2025/2026 texts, source versions and full hashes: ownnl/Xe863_law.json
  -- and ownnl/Xe863_social_law.json; existing Cover law comments name the URLs.
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Heffingen op loon uit vroegere dienstbetrekking",
    statute := "Wet LB1964 art.10; Wet IB2001 arts.3.81,8.1(1)(e),8.10,8.11; Wfsv8(1),(3),16(2)(a); Zvw42-43: ordinary former-employment cash in annual Box1 and national-insurance bases, outside current-work income and employee-insurance wages",
    taxable := fun a _ => if TaxKernel.K.«formerEmploymentPayment».has a || TaxKernel.K.«severanceToOwnCompany».has a then 0 else TaxKernel.K.«terminationPayment».int a,
    acts := [.alias TaxKernel.K.«formerEmploymentPayment»] },
  -- Requested optional payment under Pensioenwet69a, supported2025/2026 keys:
  -- Stb2021,21 enig artikel: "met uitzondering van de artikelen I, II, III,
  -- IV en V, onderdelen C en F, die in werking treden op een nader bij
  -- koninklijk besluit te bepalen tijdstip". The pension election is excluded.
  -- Kamerstuk36154K, minister30March2026: "De invoering ... wordt uitgesteld
  -- van 1 juli 2026 naar 1 januari 2029"; this is an intended commencement,
  -- not a rule activating a future model key. L,17April2026 confirms deferral.
  -- https://zoek.officielebekendmakingen.nl/stb-2021-21.html (issued2021-01-21)
  -- ownnl/pension_commencement_stb_2021_21.html
  -- SHA2567d8dc83acb1c3eae20c0570fc7da7fce8b2147e44a3643c879ff256a2abd254b
  -- https://zoek.officielebekendmakingen.nl/kst-36154-K.html (issued2026-03-30)
  -- ownnl/pension_commencement_kst_36154_K.html
  -- SHA25669cecf9c8659a45d5fcd85a548a4e0621b1889f129c52856d6e348a3d1503410
  -- https://zoek.officielebekendmakingen.nl/kst-36154-L.html (issued2026-04-17)
  -- ownnl/pension_commencement_kst_36154_L.html
  -- SHA2568b427227d7ec8f5302caa6a5b853a6b5b2ae99b0999effaae62237dbe9c6bbcb
  -- A request produces no payment in2025/2026. Actual ordinary pension cash
  -- belongs in pension or retirementLumpSumReceived, regardless of an election.
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Keuze voor bedrag ineens bij pensioeningang",
    statute := "Stb2021,21 enig artikel; Kamerstuk36154K/L: Pensioenwet69a election not commenced in2025/2026; requested amount is not received income",
    taxable := fun _ _ => 0, acts := [] },
  -- Actually received ordinary taxable pension cash: the existing pension
  -- assessment supplies Box1 tax and contributions, annual limits and age rules.
  -- Wet IB3.81/3.82; Wfsv8(1): "het belastbare inkomen uit werk en woning";
  -- Zvw43(2)(a): pension wage in individual contribution income, subject to43(5).
  -- Official2025/2026 Wfsv/Zvw copies, URLs/hashes: Corporate/Cover and the
  -- share-pay rule below; operative text retained in pension_receipt_law.json.
  { key := TaxKernel.K.«retirementLumpSumReceived», who := .adult, name := "Ontvangen eenmalige pensioenuitkering",
    statute := "Wet IB2001 arts.3.81,3.82; Wfsv8(1); Zvw43(2)(a),(5): actually received ordinary taxable pension cash in annual income and contribution bases,2025/2026",
    taxable := fun a _ => TaxKernel.K.«retirementLumpSumReceived».int a, acts := [.add TaxKernel.K.«pension» .income] },
  -- WetLB13a(1)(b),2025/2026: "vorderbaar en tevens inbaar wordt".
  -- Already collectible cash redirected at payment, without a valid prospective
  -- change of terms, retains wage character. The declared amount is separate
  -- from wages already entered; genuine qualifying employer plan funding keeps
  -- the existing treatment. This classification does not adjudicate agreements.
  -- https://wetten.overheid.nl/BWBR0002471/2025-01-01 and /2026-01-01;
  -- held officialXML/handbook9.2, dated versions/full hashes: ownnl/X24c04da3_law.json.
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Werkgeverspensioenpremie",
    statute := "WetLB10(1)-(2),11(1)(c),13a(1)(b),18(3),18a(1)-(3),18ga(1); UR LB2011 3.12(1),4.1: declared current cash, ordinary pension/cash allocation, or fresh nonqualifying third-party funded right valued at deposit less explicitly inspector-separated ordinary qualifying funding; existing rights under19b require separate valuation",
    taxable := pensionCashWagesCents,
    acts := [.addWagesCents] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Bijtelling auto van de zaak",
    statute := "Wet LB 1964 art.13bis; Wet IB2001 art.3.81; Handboek Loonheffingen 2025/2026 section23.3.12: highest addition for the ordinary single-driver simultaneous-car profile; existing annual valuation retained",
    -- WetLB13bis; Handboek23.3.12, both2025/2026:
    -- "U houdt alleen rekening met de bijtelling van de auto met de hoogste
    -- bijtelling." One unmarried adult without children is the supported
    -- single-driver household. Both positive prices share the existing adult's
    -- fuel/cohort/private-use/contribution profile; addition is monotone in price.
    -- The alias action adds to carListPrice, so supply only the positive excess.
    -- Different per-car profiles, multiple drivers, sequential use and special
    -- findings by the authority are outside this path. National Netherlands;
    -- dated official articles/handbooks, quotes, URLs, hashes and conditions:
    -- ownnlb/X83ac0caf_law.json. Annual car rates and valuation remain unchanged.
    taxable := fun a h =>
      let singleDriver := ((TaxKernel.K.«adults».arr h).toList).length == 1 && !(TaxKernel.K.«married».bool h) &&
        ((TaxKernel.K.«children».arr h).toList).isEmpty
      if singleDriver && 0 < TaxKernel.K.«carListPrice».int a && 0 < TaxKernel.K.«companyCarListPrice».int a then
        pos (TaxKernel.K.«companyCarListPrice».int a - TaxKernel.K.«carListPrice».int a)
      else TaxKernel.K.«companyCarListPrice».int a,
    acts := [.alias TaxKernel.K.«carListPrice»] },
  -- Ordinary recognised current-employment share pay, 2025/2026.
  -- Wet LB10: "Loon is al hetgeen uit een dienstbetrekking ... wordt genoten";
  -- 10a(1): "de waarde in het economische verkeer ... ten tijde van" exercise
  -- if immediately tradable, otherwise "het verhandelbaar worden".
  -- Input supplies recognised taxable wage benefit, not an unrecognised grant.
  -- Wfsv16(1): "het loon en de gage overeenkomstig de Wet op de loonbelasting".
  -- Zvw42(1)(a): "loon overeenkomstig de Wet op de loonbelasting 1964 uit ...
  -- tegenwoordige dienstbetrekking". Ordinary insured employment profile;
  -- final-levy pay, director exceptions and former-employment options require
  -- separate classification. The existing annual rates/caps remain in force.
  -- Wet LB official2025/2026 XML copies (BWBR0002471):
  -- https://wetten.overheid.nl/BWBR0002471/2025-01-01
  -- owners/NL/pension_lb_2025-01-01_1.xml.gz SHA256fba2434ed6d86c5d4fe6c111f8c0b03e10b9f3a97163df5bb3576bbb6d47a0e9
  -- https://wetten.overheid.nl/BWBR0002471/2026-01-01
  -- owners/NL/pension_lb_2026-01-01_2.xml.gz SHA256563f88e71ffdd09b8e2f6562e0b492297f44a1a48c294e3311293cc81dd958fa
  -- Wfsv16 official2025/2026 copies and hashes: Cover.sevCharges comment.
  -- https://wetten.overheid.nl/BWBR0018450/2025-01-01
  -- owners/NL/zvw-2025-01-01.html SHA2565944921ba840420b50df66d4b69d0a4e3a67e062d2fce54c14a5b19c9fc840ca
  -- https://wetten.overheid.nl/BWBR0018450/2026-01-01
  -- owners/NL/zvw-2026-01-01.html SHA2568ee1ffd404e0bfe437aed8189c216563e8f1d79088f0c00f3455872bb21c69f2
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Loon uit werknemersaandelen en -opties",
    statute := "Wet LB arts.10,10a; Wfsv art.16(1); Zvw art.42(1)(a): recognised ordinary current-employment share pay in wage tax and contribution bases; annual rates/caps and ordinary employee profile retained",
    -- WetLB10(1), Wfsv16(1), both2025/2026: "al hetgeen uit een
    -- dienstbetrekking ... wordt genoten". Preserve the same complete wage
    -- basis when an earlier recognised component created wagesExact.
    -- Original dated text/hashes: ownnl/X4c_law.json; annual rates unchanged.
    taxable := fun a _ => match a.getObjValD TaxKernel.K.«employeeShareBenefit».name with
      | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
      | _ => (0 : Int),
    acts := [.addWagesCents] },
  { key := TaxKernel.K.«homeLoanInterest», who := .household, name := "Hypotheekrenteaftrek eigen woning",
    statute := "Wet IB 2001 art. 3.119a, 3.120 (aftrekbare kosten eigen woning), art. 3.112 (eigenwoningforfait), art. 2.10 lid 2-3 (aftrekbeperking)",
    taxable := fun h _ => TaxKernel.K.«homeLoanInterest».int h, acts := [.alias TaxKernel.K.«ownHomeMortgageInterest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Loonbelasting van het kind",
    statute := "Wet IB 2001 art. 2.1 (ieder natuurlijk persoon is belastingplichtig), art. 3.80",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Huisvesting door de werkgever",
    statute := "Wet LB 1964 arts.10(1),13(1); Wfsv arts.8(1),(3),16(1): recognised taxable current-employment private housing value in the common wage basis",
    -- WetLB10(1),13(1), Wfsv8(1),(3),16(1), both2025/2026:
    -- "Niet in geld genoten loon wordt in aanmerking genomen naar de waarde";
    -- "premie-inkomen ... het belastbare inkomen uit werk en woning".
    -- Retain the supplied taxable value and existing employment classification;
    -- update wagesExact with the same amount when earlier recognised pay set it.
    -- Occupational-dwelling valuation, employee contributions and final-levy
    -- classification are not inferred. Netherlands national dated originals,
    -- URLs, SHA256, operative text and conditions: ownnlb/X193fb96b_law.json.
    taxable := fun a _ => match a.getObjValD TaxKernel.K.«employerHousingValue».name with
      | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
      | _ => (0 : Int),
    acts := [.addWagesCents] },
  -- Wet IB 2001 arts.2.18 and8.10(2), both2025/2026: verzamelinkomen
  -- includes "het inkomen uit aanmerkelijk belang" and the general credit is
  -- reduced by "het gedeelte van het verzamelinkomen" above the annual limit.
  -- Arts.8.3-8.6 allocate that credit to income tax and national insurance.
  -- Route recognised current-year Box2 benefits through the existing resident
  -- household assessment, retaining its annual schedule, credits and partner
  -- allocation; Box2 benefits do not become national-insurance premium income.
  -- Recognised substantial-interest income is supplied by these existing keys;
  -- acquisition basis, foreign-resident classification and loss carryover need
  -- their separate facts. Current-year combination/offset remains unchanged.
  -- https://wetten.overheid.nl/BWBR0011353/2025-07-01
  -- nl/law/ib2001_g2025.html SHA25602dd013826869b6940ec4adb7a2a330079fb5252a90d032d6578eb88be8e8f3c
  -- https://wetten.overheid.nl/BWBR0011353/2026-02-21
  -- owners/NL/ib-2026-february.html SHA2567dfc78ef5d2156d0043c46df7c7a55d7708298fcf8096d120c0059a15004f11f
  { key := TaxKernel.K.«ownCompanyDividends», who := .adult, name := "Inkomstenbelasting box 2 (aanmerkelijk belang)",
    statute := "Wet IB 2001 arts.4.6/4.12/4.19/4.47; art.2.12, 2025: gezamenlijke voordelen, 24,5% tot EUR67.804, vaste voet EUR16.611, daarna31%; actuele verliesverrekening, geen verliesoverdracht; https://wetten.overheid.nl/BWBR0011353/2025-07-01",
    taxable := fun a _ => if 0 < TaxKernel.K.«ownCompanyDividends».int a then ownCompanyBox2Total a else 0,
    acts := [.add TaxKernel.K.«nlBox2» .income] },
  { key := TaxKernel.K.«ownCompanyShareGain», who := .adult, name := "Inkomstenbelasting box 2 (aanmerkelijk belang)",
    statute := "Wet IB 2001 arts.4.6/4.12/4.19/4.47; art.2.12, 2025: gezamenlijke voordelen, 24,5% tot EUR67.804, vaste voet EUR16.611, daarna31%; actuele verliesverrekening, geen verliesoverdracht; https://wetten.overheid.nl/BWBR0011353/2025-07-01",
    taxable := fun a _ => if 0 < TaxKernel.K.«ownCompanyDividends».int a || TaxKernel.K.«ownCompanyShareGain».int a == 0 then 0
      else ownCompanyBox2Total a,
    acts := [.add TaxKernel.K.«nlBox2» .income] },
  { key := TaxKernel.K.«ownCompanyLiquidationGain», who := .adult, name := "Inkomstenbelasting box 2 (aanmerkelijk belang)",
    statute := "Wet IB 2001 arts.4.6/4.12/4.19/4.47; art.2.12, 2025: gezamenlijke voordelen, 24,5% tot EUR67.804, vaste voet EUR16.611, daarna31%; actuele verliesverrekening, geen verliesoverdracht; https://wetten.overheid.nl/BWBR0011353/2025-07-01",
    taxable := fun a _ => if 0 < TaxKernel.K.«ownCompanyDividends».int a || TaxKernel.K.«ownCompanyShareGain».int a != 0 then 0
      else ownCompanyBox2Total a,
    acts := [.add TaxKernel.K.«nlBox2» .income] } ]

def rules26 : List Rule := rules25.map fun r =>
  if [TaxKernel.K.«ownCompanyDividends», TaxKernel.K.«ownCompanyShareGain», TaxKernel.K.«ownCompanyLiquidationGain»].contains r.key then
    { r with statute := "Wet IB 2001 arts.4.6/4.12/4.19/4.47; art.2.12, 2026: gezamenlijke voordelen, 24,5% tot EUR68.843, vaste voet EUR16.866, daarna31%; actuele verliesverrekening, geen verliesoverdracht; https://wetten.overheid.nl/BWBR0011353/2026-01-01",
             acts := [.add TaxKernel.K.«nlBox2» .income] }
  else r

def disp25 : List DispRule := [
  { key := TaxKernel.K.«donatedToCharity», name := "Gift aan een ANBI",
    statute := "Wet IB 2001 art. 6.32-6.39 (giftenaftrek boven 1 % en tot 10 % van het verzamelinkomen; een gift in natura voor de waarde in het economisch verkeer)",
    rw := charityRw2 true 2 } ]

def disp26 : List DispRule := disp25

end NlGlobal.HouseholdConcepts

namespace NlGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-- WetLB11(1)(c),18(3), both2025/2026; national Netherlands:
"volgens de in of krachtens hoofdstuk IIB gestelde normeringen en beperkingen";
"De inspecteur beslist op het verzoek bij voor bezwaar vatbare beschikking".
Being below an ordinary premium ceiling does not establish a qualifying right.
All positive unclassified funding requires qualification/valuation information.
The flag pensionQualifiedExemptRight declares that the ENTIRE entered funding
purchases fully exempt qualifying pension rights under the applicable year's
plan conditions and limits, including any applicable legally established special
room; it excludes collectible cash and nonqualifying rights. No qualification
is inferred from the amount, pensionable pay or an ordinary employer label.
Existing collectible-cash, contemporaneous cash-split and fresh-right/inspector
profiles retain their respective classification and calculations. This status
change does not impose an ordinary premium ceiling on other lawful plan types.
Official2025-01-01 /2026-01-01 XML URLs, hashes, originals and scope:
ownnl/Xc299d165_law.json. No annual amount or wage valuation changes. -/
def pensionFundingNeedsReview (_year : Int) (a : Json) : Bool :=
  let contribution := match a.getObjValD TaxKernel.K.«employerPensionContribution».name with
    | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
    | _ => (0 : Int)
  let classified := TaxKernel.K.«pensionFundingFromCollectibleWages».bool a ||
    TaxKernel.K.«pensionFreshNonqualifyingThirdPartyRight».bool a ||
    TaxKernel.K.«pensionQualifiedExemptRight».bool a || pensionOrdinaryThirdPartyProfile a ||
    (TaxKernel.K.«pensionOrdinaryFullYearFullTimeCashSplit».bool a && TaxKernel.K.«pensionableAnnualPay».has a)
  !classified && decide (0 < contribution)

/-- Wet IB2001 5.2(1): "aan het begin van het kalenderjaar (peildatum)";
5.3(1): "De rendementsgrondslag is de waarde van de bezittingen verminderd met
 de waarde van de schulden". Nonzero receipts do not establish those values.
Each passive flow is checked separately, including negative/cancelling flows
and sub-euro amounts. Explicit numeric zero balances count as supplied inputs.
Existing balance/actual-return formulas are unchanged; no balance is inferred.
National Netherlands, both2025/2026; official dated URLs, operative words,
hashes and coverage conditions: ownnl/Xf2d274c3_law.json. -/
def box3StockInputsMissing (h : Json) : List String :=
  let numeric := fun k => match h.getObjValD k with
    | .num _ => true
    | _ => false
  let flow := (["interest", "dividends", "capitalGains", "rentalIncome"] : List String).any
    (fun k => match h.getObjValD k with
      | .num n => n.mantissa != 0
      | _ => false)
  if !flow || numeric "nlBank" || numeric "nlOtherAssets" then []
  else ["nlBank", "nlOtherAssets"] ++ (if numeric "nlDebts" then [] else ["nlDebts"])

/-- Pension and Box3 input coverage under WetLB11/18a/18ga/19b and WetIB5.2/5.3;
merge missing facts. The uncommenced Pensioenwet69a election remains separate.
Supported years retain their respective annual limits and numerical formulas. -/
def pensionRequestStatus (m : GlobalModel) : GlobalModel :=
  { m with
      pit := fun args c =>
        let prior := m.pit args c
        if !["2025", "2026"].contains (toString m.year) then prior else
        let year := if m.year == 2026 then 2026 else 2025
        let missing := box3StockInputsMissing c.raw ++
          (if ((TaxKernel.K.«adults».arr c.raw).toList).any (pensionFundingNeedsReview year) then
            ["employerPensionContribution"] else [])
        if missing.isEmpty then prior else
          let priorInputs := ((TaxKernel.K.«uncomputedInputs».arr prior).toList).filterMap (fun j => (j.getStr?).toOption)
          let inputs := (priorInputs ++ missing).foldl
            (fun acc k => if acc.contains k then acc else acc ++ [k]) ([] : List String)
          (prior.setObjVal! TaxKernel.K.«assessmentStatus».name (Json.str "incomplete")).setObjVal!
            TaxKernel.K.«uncomputedInputs».name (toJson inputs),
      unsupported := fun args g =>
      let prior := m.unsupported args g
      if !["2025", "2026"].contains (toString m.year) then prior else
      let year := if m.year == 2026 then 2026 else 2025
      let funding := "1100/2100/2200 grade C: positive employer pension funding is unclassified. Pension qualification, applicable annual limits or special entitlement and taxable valuation are not computed; displayed charges exclude this uncomputed funding. The PIT result marks assessmentStatus=incomplete. WetLB10(2),11(1)(c),18(3),18a/18ga/19b require the legal facts; an amount below an ordinary ceiling does not establish exemption."
      let prior := if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (pensionFundingNeedsReview year) &&
          !prior.contains funding then prior ++ [funding] else prior
      let stock := "1100 grade C: passive financial/property flows lack Box3 balance-sheet inputs. January1 asset/debt values and complete liability are uncomputed; receipts alone do not establish them. PIT and global result mark assessmentStatus=incomplete and list missing inputs. WetIB5.2/5.3; proved lower actual return requires the existing whole-portfolio declaration under5.25."
      let prior := if !(box3StockInputsMissing (hhJ g)).isEmpty && !prior.contains stock then
          prior ++ [stock] else prior
      let note := "Pensioenwet69a: the requested partial pension payment is unavailable for2025/2026; no cash receipt is recognized. Actually received taxable pension cash remains subject to the ordinary assessment."
      if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«retirementLumpSum».int a > 0) &&
          !prior.contains note then prior ++ [note]
      else prior }

def dated (d : DatedModel) : DatedModel :=
  let wrapped := wrapDated rules25 rules26 disp25 disp26 d
  { wrapped with
      base := pensionRequestStatus (wrapped.base)
      years := wrapped.years.map pensionRequestStatus }
def model (m : GlobalModel) : GlobalModel := pensionRequestStatus (wrap rules25 disp25 m)

end NlGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : NlGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : NlGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : NlGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : NlGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : NlGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : NlGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard NlGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard NlGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (NlGlobal.HouseholdConcepts.arr (NlGlobal.HouseholdConcepts.hhJ (NlGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (NlGlobal.HouseholdConcepts.num a "selfEmployment", NlGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (NlGlobal.HouseholdConcepts.arr (NlGlobal.HouseholdConcepts.hhJ (NlGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (NlGlobal.HouseholdConcepts.num a "selfEmployment", NlGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (NlGlobal.HouseholdConcepts.arr (NlGlobal.HouseholdConcepts.hhJ (NlGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (NlGlobal.HouseholdConcepts.num a "selfEmployment", NlGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end

-- provenance: property (L057 reviewer D14: the typed key test agrees with the name test it replaced on every rule of the lists the code runs on)
#guard (NlGlobal.HouseholdConcepts.rules25).all fun r => (r.key == TaxKernel.K.«ownCompanyDividends») == (r.key.name == "ownCompanyDividends") && (r.key == TaxKernel.K.«ownCompanyShareGain») == (r.key.name == "ownCompanyShareGain") && (r.key == TaxKernel.K.«ownCompanyLiquidationGain») == (r.key.name == "ownCompanyLiquidationGain")
