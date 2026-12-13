import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import JpTax.Social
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

namespace JpGlobal.HouseholdConcepts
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

/-- L058/L057 (reviewer D5 2026-12-12, as D4 for the other copies): a rule's `key` and an act's `field` / `key` are declared
input keys (`TaxKernel.K`), not Strings: a misspelt or undeclared name no longer compiles. Where the JSON name is needed
it is `InputKey.name`, read through this coercion. -/
local instance : Coe TaxKernel.InputKey String := ⟨TaxKernel.InputKey.name⟩

/-- the child's investment income as one amount, split by `childLine` into dividends (its own dividends, up to the amount) and interest (the rest): a split target, not an input key; declared here (`registered := false`) -/
def interest_dividendsKey : TaxKernel.InputKey := ⟨"interest+dividends", .amount, "as the 1.x model reads it", .zero, false⟩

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
  -- model review, 2 Dec 2026: `interest+dividends` is ONE own return of the child holding both kinds (one set of allowances):
  -- of the amount x, the child's own `dividends` (at most x) go to `dividends`, the rest to `interest`.
  let cDiv := if field == "interest+dividends" then min x (max 0 (num (((TaxKernel.K.«children».arr (hhJ g)).toList).getD i Json.null) "dividends")) else 0
  let hc := if field == "interest+dividends" then setI (TaxKernel.K.«interest».setInt hc (x - cDiv)) "dividends" cDiv
    else if adultFields.contains field then hc else setI hc field x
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

end JpGlobal.HouseholdConcepts

namespace JpGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Japan (e-Gov 法令検索: 所得税法, 租税特別措置法) -/

private def ordinaryDCMonthLimit (year month : Nat) : Nat :=
  -- 確定拠出年金法施行令11条1号:「五万五千円」; 令和7年政令442号, 2026-12-01:「六万二千円」.
  if year == 2026 && month == 12 then 62000 else 55000

private def ordinaryDCCalendarLimit (year : Nat) : Nat :=
  ((List.range 12).map fun index => ordinaryDCMonthLimit year (index + 1)).sum

-- provenance: statute (expected values = amounts printed in the in-force text: 確定拠出年金法施行令 第11条第1号, law/egov/dc_rei_2026-01-01.txt and law/egov/dc_rei_2026-12-11.txt)
/-- 確定拠出年金法施行令 第11条第1号 (e-Gov): 他制度加入者以外の企業型年金加入者 「五万五千円」 (version in force 2026-01-01) and 「六万二千円」
(version of 2026-12-11, from 2026-12-01, 令和7年政令442号). Private definition: anchored here, not in Anchors.lean. -/
theorem anchor_JpGlobal_HouseholdConcepts_ordinaryDCMonthLimit :
    ordinaryDCMonthLimit 2026 1 = 55000 ∧ ordinaryDCMonthLimit 2026 11 = 55000 ∧ ordinaryDCMonthLimit 2026 12 = 62000 := by
  decide

private def confirmedOrdinaryDC (year : Nat) (adult : Json) : Bool := Id.run do
  let profile := adult.getObjValD TaxKernel.K.«jpOrdinaryEmployerDC».name
  let .ok payments := profile.getObjValAs? (List Nat) "employerYenByContributionMonth" | return false
  return TaxKernel.K.«approvedSingleEmployerAllYear».bool profile && TaxKernel.K.«noOtherPlanOrParticipantFunding».bool profile &&
    payments.length == 12 && (adult.getObjValAs? Nat "employerPensionContribution").toOption == some payments.sum &&
    payments.zipIdx.all fun (amount, index) => amount ≤ ordinaryDCMonthLimit year (index + 1)

private def employerDCRule (year : Nat) : Rule :=
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "企業型確定拠出年金の事業主掛金 (拠出限度額超)",
    statute := "所得税法施行令64条1項4号; 確定拠出年金法20条・同施行令11条1号 (各月末の区分; 令和7年政令442号)",
    taxable := fun adult _ => if TaxKernel.K.«jpOrdinaryEmployerDC».has adult then 0 else
      pos (TaxKernel.K.«employerPensionContribution».int adult - ordinaryDCCalendarLimit year), acts := [.add TaxKernel.K.«wages» .income] }

private def employerDCDiagnostics (year : Nat) (adult : Json) (index : Nat) : List String :=
  if TaxKernel.K.«employerPensionContribution».int adult ≤ 0 && !TaxKernel.K.«jpOrdinaryEmployerDC».has adult then [] else
  let limit := ordinaryDCCalendarLimit year
  if !TaxKernel.K.«jpOrdinaryEmployerDC».has adult then
    [s!"Employer corporate DC annual-only estimate for adult {index + 1}: JPY {limit} across the twelve calendar months assumes an approved plan, continuous ordinary membership with one employer and no other plan or participant funding. Any excess shown as wages assumes it was paid as taxable cash not already in wages; the funding limit does not establish that. Supply jpOrdinaryEmployerDC for a documented regular monthly funding schedule."]
  else if confirmedOrdinaryDC year adult then
    [s!"Employer corporate DC confirmed for adult {index + 1}: the qualifying employer payments for the twelve contribution months are excluded from salary under 所得税法施行令64条1項4号. Ordinary calendar-month capacity JPY {limit}."]
  else
    [s!"Employer corporate DC unassessed for adult {index + 1}: confirm approvedSingleEmployerAllYear, noOtherPlanOrParticipantFunding, and twelve nonnegative employerYenByContributionMonth matching the reported amount and ordinary month-end limits. Other plans, uneven funding, transfers and the disposition of an excess need separate facts; include actual outside-plan cash salary in wages, not as employer funding."]

/-! model review, 2 Dec 2026. Income stated on a child under the ordinary income keys `dividends`, `interest` or
`unearnedIncome` (before: read by no rule, so the income was untaxed; only `childInvestmentIncome` was read). One rule
set per child: the first of the three keys present leads and takes the child's whole investment income. -/
def kidKeys : List String := ["dividends", "interest", "unearnedIncome"]
def kidLead (c : Json) (k : String) : Bool := (kidKeys.find? (fun q => has c q)) == some k
def kidDiv (c : Json) : Int := max 0 (TaxKernel.K.«dividends».int c)
def kidOrd (c : Json) : Int := max 0 (TaxKernel.K.«interest».int c) + max 0 (TaxKernel.K.«unearnedIncome».int c)
def kidAll (c : Json) : Int := kidDiv c + kidOrd c
def kidRulesFor (k : TaxKernel.InputKey) : List Rule := [
  { key := k, who := .child, name := "子の利子・配当 (本人課税)",
    statute := "所得税法 5条 (居住者は納税義務者), 12条 (実質所得者課税), 23条, 24条; 租税特別措置法 3条, 8条の4, 8条の5",
    taxable := fun c _ => if kidLead c k.name && (true) then kidAll c else 0, acts := [.own interest_dividendsKey] } ]
def kidRules : List Rule := kidRulesFor TaxKernel.K.«dividends» ++ kidRulesFor TaxKernel.K.«interest» ++ kidRulesFor TaxKernel.K.«unearnedIncome»

def rules25 : List Rule := kidRules ++ [
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "事業所得 (農業)",
    statute := "所得税法 27条 (農業から生ずる所得は事業所得), 37条",
    taxable := fun a _ => TaxKernel.K.«farmIncome».int a, acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "事業所得",
    statute := "所得税法 27条 (事業所得: 総収入金額から必要経費を控除), 37条",
    taxable := fun a _ => let r := TaxKernel.K.«businessRevenue».int a; pos (r - TaxKernel.K.«businessCosts».int a), acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "退職によらない一時金 (給与所得)",
    statute := "所得税法 30条1項: 退職所得とは「退職手当、一時恩給その他の退職により一時に受ける給与及びこれらの性質を有する給与」; 28条1項: a lump sum stated with employmentContinues true is not received by reason of retirement and is employment income (給与等), with social insurance on it as pay",
    taxable := fun a _ => if TaxKernel.K.«employmentContinues».bool a then TaxKernel.K.«terminationPayment».int a else 0, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "退職所得 (分離課税)",
    statute := "所得税法 30条 (退職所得控除: 勤続20年まで1年40万円、超える部分70万円; 2分の1; 特定役員・短期退職手当等), 89条, 201条; 地方税法 50条の2, 328条",
    taxable := fun a _ => if TaxKernel.K.«employmentContinues».bool a then 0 else TaxKernel.K.«terminationPayment».int a, acts := [.alias TaxKernel.K.«retirementAllowance»] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "確定拠出年金等の一時金 (退職所得とみなす)",
    statute := "所得税法 31条 (確定給付企業年金・確定拠出年金の一時金は退職手当等とみなす), 30条",
    taxable := fun a _ => TaxKernel.K.«retirementLumpSum».int a, acts := [.alias TaxKernel.K.«retirementAllowance»] },
  employerDCRule 2025,
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "ストックオプション等の経済的利益",
    statute := "所得税法 28条, 所得税法施行令 84条 (権利行使時の経済的利益は給与所得); 租税特別措置法 29条の2 (税制適格ストックオプション: 行使時課税なし)",
    taxable := fun a _ => if TaxKernel.K.«employeeShareScheme».bool a then 0 else TaxKernel.K.«employeeShareBenefit».int a, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«homeLoanBalance», who := .household, name := "住宅借入金等特別控除",
    statute := "租税特別措置法 41条 (年末残高の0.7%、借入限度額は住宅の区分による)",
    taxable := fun h _ => TaxKernel.K.«homeLoanBalance».int h, acts := [.alias TaxKernel.K.«mortgageBalance»] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "子の利子・配当 (本人課税)",
    statute := "所得税法 5条 (居住者は納税義務者), 23条, 24条; 租税特別措置法 3条 (利子の源泉分離課税 15.315%)",
    taxable := fun c _ => TaxKernel.K.«childInvestmentIncome».int c, acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "子の給与所得 (本人課税)",
    statute := "所得税法 5条, 28条 (給与所得); 56条 (生計を一にする親の事業から受ける対価は子の所得の計算上ないものとみなす)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c then 0 else TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "生計を一にする親族への給与 (事業所得の必要経費不算入)",
    statute := "所得税法 56条 (生計を一にする親族に支払う対価は必要経費に算入しない; 57条 青色事業専従者給与の特例は届出が必要、適用しない)",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [] },
  { key := TaxKernel.K.«taxFavouredAccountIncome», who := .household, name := "Dividends on listed shares held in a tax-exempt account",
    statute := "租税特別措置法 第九条の八（非課税口座内の少額上場株式等に係る配当所得の非課税：非課税口座内上場株式等の配当等については、所得税を課さない）、第三十七条の十四",
    taxable := fun h _ => 0 - min (pos (TaxKernel.K.«taxFavouredAccountIncome».int h)) (pos (TaxKernel.K.«dividends».int h)), acts := [.add TaxKernel.K.«dividends» .income] } ]

def rules26 : List Rule := rules25.map fun rule =>
  if rule.key.name == TaxKernel.K.«employerPensionContribution».name then employerDCRule 2026 else rule

def disp25 : List DispRule := [
  { key := TaxKernel.K.«acquiredBy», name := "贈与・相続・遺贈により取得した資産の取得費",
    statute := "所得税法 60条 1項 1号 (贈与、相続又は遺贈により取得した資産は、前所有者の取得費と取得時期を引き継ぐ)",
    rw := basisRw false false false },
  { key := TaxKernel.K.«donatedToCharity», name := "法人に対する資産の贈与 (時価による譲渡とみなす) と寄附金控除",
    statute := "所得税法 59条 1項 1号 (法人への贈与は時価で譲渡したものとみなす), 78条 (寄附金控除); 租税特別措置法 40条 (国税庁長官の承認による非課税は適用しない)",
    rw := charityRw false true } ]

def disp26 : List DispRule := disp25

end JpGlobal.HouseholdConcepts

namespace JpGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

private structure PensionAward where
  month : Nat
  standard : Int
  premium : Int
  employee : Option Int

private structure DirectAward where
  month : Nat
  value : Int
  age : Nat
  cashSettlement : Bool

private def directAward? (adult : Json) : Option DirectAward := do
  guard (!(TaxKernel.K.«jpMonthlySharePay».has adult))
  let profile ← (adult.getObjVal? TaxKernel.K.«jpPensionShareBonus».name).toOption
  let age ← (adult.getObjValAs? Nat "age").toOption
  let benefit ← (adult.getObjValAs? Int "employeeShareBenefit").toOption
  let month ← (profile.getObjValAs? Nat "paymentMonth").toOption
  let value ← (profile.getObjValAs? Int "finalInKindValueYen").toOption
  guard (age < 70 && benefit > 0 && value > 0 && month ≥ 1 && month ≤ 12)
  guard (!(TaxKernel.K.«employeeShareScheme».has adult) || (adult.getObjValAs? Bool "employeeShareScheme").toOption == some false)
  guard ((profile.getObjValAs? Bool "singleAnnualDirectAwardForWork").toOption == some true &&
         (profile.getObjValAs? Bool "ordinaryNonExemptPensionMonth").toOption == some true)
  return { month, value, age, cashSettlement := (profile.getObjValAs? String "employeeSettlement").toOption == some "cashNoSpecialAgreement" }

private def pensionAward? (adult : Json) : Option PensionAward := do
  let award ← directAward? adult
  -- 厚生年金保険法3(1)(4),24条の4,25,81,82: standardise the month's assessed in-kind award before splitting the premium.
  let standard := min 1500000 (award.value / 1000 * 1000)
  let premium := standard / 1000 * 183
  -- 厚生年金保険法81,82(1),84(2): collection determines the whole-yen split, not the assessed premium.
  let employee := if premium % 2 == 0 || award.cashSettlement then some ((premium + 1) / 2) else none
  return { month := award.month, standard, premium, employee }

private def awardAdults (g : CanonGlobal) : List Json :=
  if g.entity == .household && (g.year == 2025 || g.year == 2026) then (TaxKernel.K.«adults».arr (hhJ g)).toList else []

private def pensionAwardCharges (g : CanonGlobal) : List Charge :=
  (awardAdults g).zipIdx.flatMap fun (adult, index) =>
    match pensionAward? adult with
    | some ⟨month, standard, premium, some employee⟩ => if standard == 0 then [] else
      let event := s!"adult {index + 1}, month {month}"
      let statute := "厚生年金保険法3(1)(4),9,24条の4,25,81,82,84(2); JPS premium table: standard in-kind bonus, ordinary insured month"
      [flatCharge .sscEmployee "厚生年金保険料 (現物賞与, employee)" employee event .social .entity statute standard,
       flatCharge .sscEmployer "厚生年金保険料 (現物賞与, employer)" (premium - employee) event .social .employer statute standard]
    | _ => []

private def tokyoCalendarProfile (g : CanonGlobal) (adult : Json) : Bool :=
  [g.raw, hhJ g, adult].all fun site => !(TaxKernel.K.«jpContributionBasis».has site) &&
    (!(TaxKernel.K.«jpPrefectureIndex».has site) || (site.getObjValAs? Nat "jpPrefectureIndex").toOption == some 12) &&
    (!(TaxKernel.K.«jpHealthPrefecture».has site) || TaxKernel.K.«jpHealthPrefecture».str site == "Tokyo")

private def tokyoMedicalCareBp (year month : Nat) (care : Bool) : Int :=
  if year == 2025 && month < 3 then (if care then 1158 else 998)
  else if year == 2025 || month < 3 then (if care then 1150 else 991)
  else if care then 1147 else 985

private def tokyoSupportBp (year month : Nat) : Int := if year == 2026 && month ≥ 4 then 23 else 0

-- provenance: statute (expected values = rates printed in the in-force text: 協会けんぽ 東京支部 令和8年度 保険料額表, law/kyoukai_r8_13tokyo_20261211.txt)
/-- 協会けんぽ 東京支部 保険料額表 令和８年４月分: 健康保険料率 9.85% (介護保険第２号被保険者に該当しない場合), 11.47% (該当する場合),
子ども・子育て支援金 0.23% (from 令和８年４月分). Private definitions: anchored here, not in Anchors.lean. -/
theorem anchor_JpGlobal_HouseholdConcepts_tokyoMedicalCareBp :
    tokyoMedicalCareBp 2026 4 false = 985 ∧ tokyoMedicalCareBp 2026 4 true = 1147 ∧ tokyoMedicalCareBp 2026 12 false = 985 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- See above: 子ども・子育て支援金 0.23% from 令和８年４月分, none before. -/
theorem anchor_JpGlobal_HouseholdConcepts_tokyoSupportBp :
    tokyoSupportBp 2026 4 = 23 ∧ tokyoSupportBp 2026 12 = 23 ∧ tokyoSupportBp 2026 3 = 0 := by
  decide

-- provenance: statute (expected values = amounts printed in the in-force text: 厚生年金保険法 第24条の4, 第81条, law/egov/kosei_nenkin_2026-12-11.txt)
/-- 厚生年金保険法 第24条の4: 標準賞与額 = 賞与額の千円未満の端数を切り捨て, 「百五十万円」を超えるときは百五十万円; 第81条: 保険料率
「平成二十九年九月以後の月分 千分の百八十三・〇〇」. Private definition: anchored here, not in Anchors.lean. -/
theorem anchor_JpGlobal_HouseholdConcepts_pensionAward :
    (pensionAward? (Json.mkObj [("age", toJson (40 : Nat)), ("employeeShareBenefit", toJson (1 : Int)), (TaxKernel.K.«jpPensionShareBonus».name, Json.mkObj [("paymentMonth", toJson (6 : Nat)), ("finalInKindValueYen", toJson (2000000 : Int)), ("singleAnnualDirectAwardForWork", toJson true), ("ordinaryNonExemptPensionMonth", toJson true)])])).map (·.standard) = some 1500000 ∧
    (pensionAward? (Json.mkObj [("age", toJson (40 : Nat)), ("employeeShareBenefit", toJson (1 : Int)), (TaxKernel.K.«jpPensionShareBonus».name, Json.mkObj [("paymentMonth", toJson (6 : Nat)), ("finalInKindValueYen", toJson (2000000 : Int)), ("singleAnnualDirectAwardForWork", toJson true), ("ordinaryNonExemptPensionMonth", toJson true)])])).map (·.premium) = some (1500000 * 183 / 1000) ∧
    (pensionAward? (Json.mkObj [("age", toJson (40 : Nat)), ("employeeShareBenefit", toJson (1 : Int)), (TaxKernel.K.«jpPensionShareBonus».name, Json.mkObj [("paymentMonth", toJson (6 : Nat)), ("finalInKindValueYen", toJson (1234567 : Int)), ("singleAnnualDirectAwardForWork", toJson true), ("ordinaryNonExemptPensionMonth", toJson true)])])).map (·.standard) = some 1234000 ∧
    (pensionAward? (Json.mkObj [("age", toJson (40 : Nat)), ("employeeShareBenefit", toJson (1 : Int)), (TaxKernel.K.«jpPensionShareBonus».name, Json.mkObj [("paymentMonth", toJson (6 : Nat)), ("finalInKindValueYen", toJson (1234567 : Int)), ("singleAnnualDirectAwardForWork", toJson true), ("ordinaryNonExemptPensionMonth", toJson true)])])).map (·.premium) = some (1234000 * 183 / 1000) := by
  decide

private def premiumShares (numerator : Int) (cash standalone : Bool) : Option Int × Option Int :=
  if numerator % 20000 != 0 && !cash then (none, none) else
  let employee := (numerator + 10000) / 20000
  (some employee, if numerator % 10000 == 0 || standalone then some (numerator / 10000 - employee) else none)

private def halfYenText (numerator : Int) : String :=
  let cents := numerator / 200
  let remainder := cents % 100
  s!"{cents / 100}." ++ (if remainder < 10 then "0" else "") ++ toString remainder

private def healthAward? (g : CanonGlobal) (adult health : Json) (index : Nat) : Option (List Charge × String) := do
  let award ← directAward? adult
  let prior ← (health.getObjValAs? Int "priorFiscalStandardBonusYen").toOption
  let care ← (health.getObjValAs? Bool "category2CareAtPayment").toOption
  guard (tokyoCalendarProfile g adult && (health.getObjValAs? Bool "ordinaryPayableTokyoMonth").toOption == some true)
  guard (0 ≤ prior && prior ≤ 5730000 && prior % 1000 == 0 &&
    (if care then decide (40 ≤ award.age ∧ award.age ≤ 65) else decide (award.age ≤ 40 ∨ 65 ≤ award.age)))
  -- 健康保険法45,46,156,160,161,167(2): use the remaining April–March health cap, never the pension cap.
  let standard := min (5730000 - prior) (award.value / 1000 * 1000)
  let rate := tokyoMedicalCareBp g.year award.month care + tokyoSupportBp g.year award.month
  let grossNumerator := standard * rate
  let (employee, employer) := premiumShares grossNumerator award.cashSettlement
    ((health.getObjValAs? Bool "onlyHealthPremiumOnInvoice").toOption == some true)
  let event := s!"adult {index + 1}, month {award.month}"
  let statute := "健康保険法3(6),45,46,156,160,161,167(2); Tokyo Kyokai Kenpo bonus and settlement table" ++
    (if tokyoSupportBp g.year award.month > 0 then "; 健康保険法160条の2 (child support included)" else "")
  let charges := if standard == 0 then [] else
    employee.toList.map (fun due => flatCharge .sscEmployee "健康保険料 (東京・標準賞与, employee)" due event .social .entity statute standard) ++
    employer.toList.map (fun due => flatCharge .sscEmployer "健康保険料 (東京・標準賞与, employer)" due event .social .employer statute standard)
  let note := s!"Tokyo health bonus ({event}), standard JPY {standard}: JPY {halfYenText grossNumerator} per side before settlement." ++
    (if employee.isSome then "" else " The fractional employee allocation needs the cash settlement method; neither integer share is booked.") ++
    (if employer.isSome || employee.isNone then "" else " The employer allocation needs the full insurer invoice; no integer employer share is booked.")
  return (charges, note)

private def healthAwardResult (g : CanonGlobal) (adult : Json) (index : Nat) : List Charge × List String :=
  let profile := adult.getObjValD TaxKernel.K.«jpPensionShareBonus».name
  if !TaxKernel.K.«tokyoHealth».has profile then ([], []) else
  match healthAward? g adult (profile.getObjValD TaxKernel.K.«tokyoHealth».name) index with
  | some (charges, note) => (charges, [note])
  | none => ([], [s!"Tokyo health bonus for adult {index + 1} unassessed: confirm the ordinary insured payable month, statutory value, category-2 care at payment and cumulative standard bonuses already used in this April–March fiscal year."])

private def mixedTokyoHealth (year age : Nat) (wages value : Int) (profile : Json) (event : String) : List Charge × List String :=
  -- 健康保険法3(5),40,46,156,160,161; from April 2026 also 160条の2: apply the dated rates to the difference between assessed grades.
  let cashGrade := JpTax.kenpoStd wages
  let combinedGrade := JpTax.kenpoStd (wages + value)
  let delta := combinedGrade - cashGrade
  let care := decide (40 ≤ age ∧ age < 65)
  let label := if care then "健康・介護保険料" else "健康保険料"
  let early := tokyoMedicalCareBp year 1 care
  let late := tokyoMedicalCareBp year 3 care
  let support := tokyoSupportBp year 4
  let march := delta * (10 * late + 9 * support)
  let annual := delta * 2 * early + march
  let summary := s!"{event}, Tokyo Kyokai Kenpo: monthly health grade JPY {cashGrade} on cash, JPY {combinedGrade} on total pay. Additional annual premium JPY {halfYenText (2 * annual)} both sides, JPY {halfYenText annual} per side before settlement. March-December JPY {halfYenText (2 * march)} both sides; April-December support within that amount JPY {halfYenText (2 * delta * 9 * support)}."
  if !TaxKernel.K.«ordinaryTokyoFullYearCareGradesConfirmed».bool profile then
    ([], ["Conditional illustration only, if full-year Tokyo health coverage, stable grades and unchanged care status are confirmed: " ++ summary ++ " No health increment booked without those facts."])
  else
    let periods : List (String × Int × Int) := [(label ++ " Jan-Feb", early, 2)] ++
      (if support == 0 then [(label ++ " Mar-Dec", late, 10)] else
        [(label ++ " Mar", late, 1), (label ++ "・子ども・子育て支援金 Apr-Dec", late + support, 9)])
    let statute := "健康保険法3(5),40,46,156,160,161; 介護保険法9(2); Tokyo Kyokai Kenpo" ++
      (if support > 0 then "; 健康保険法160条の2" else "")
    let cash := TaxKernel.K.«employeeSettlement».str profile == "cashNoSpecialAgreement"
    let standalone := TaxKernel.K.«onlyHealthPremiumOnMonthlyInvoices».bool profile
    let results := periods.map fun (name, rate, months) => Id.run do
      let numerator := delta * rate
      let oldShares := premiumShares (cashGrade * rate) cash standalone
      let newShares := premiumShares (combinedGrade * rate) cash standalone
      let increase := fun (before after : Option Int) =>
        if numerator % 20000 == 0 then some (numerator / 20000) else do
          let previous ← before
          let current ← after
          return current - previous
      let employee := increase oldShares.1 newShares.1
      let employer := increase oldShares.2 newShares.2
      let lines := employee.toList.filterMap (fun due => if due == 0 then none else some
          (flatCharge .sscEmployee (name ++ " (現金・現物合算差額, employee)") (due * months) event .social .entity statute (delta * months))) ++
        employer.toList.filterMap (fun due => if due == 0 then none else some
          (flatCharge .sscEmployer (name ++ " (現金・現物合算差額, employer)") (due * months) event .social .employer statute (delta * months)))
      let notes := if employee.isNone || employer.isNone then
        [s!"{event}, {name}: JPY {halfYenText numerator} extra per side per month before settlement; an unresolved payer share is not included in the integer charges."] else []
      return (lines, notes)
    (results.flatMap Prod.fst, summary :: results.flatMap Prod.snd)

private def monthlyShareResult? (g : CanonGlobal) (adult : Json) (index : Nat) (oecd : Bool) : Option (List Charge × List String) := do
  let profile ← (adult.getObjVal? TaxKernel.K.«jpMonthlySharePay».name).toOption
  let age ← (adult.getObjValAs? Nat "age").toOption
  let value ← (profile.getObjValAs? Int "finalAnnualInKindValueYen").toOption
  if TaxKernel.K.«regularCashAndDirectSharesForTwelveMonths».bool profile then
    let wages ← (adult.getObjValAs? Int "wages").toOption
    guard (!oecd && tokyoCalendarProfile g adult && age < 70 && wages > 0 && value > 0 &&
      TaxKernel.K.«employeeShareBenefit».int adult > 0 && !TaxKernel.K.«jpPensionShareBonus».has adult &&
      (!(TaxKernel.K.«employeeShareScheme».has adult) || (adult.getObjValAs? Bool "employeeShareScheme").toOption == some false) &&
      !TaxKernel.K.«soleRegularDirectSharesForTwelveMonths».bool profile && TaxKernel.K.«ordinaryFullYearPensionGradesConfirmed».bool profile)
    -- 厚生年金保険法3(1)(iii),20,25,81(4),82(1): grade the total remuneration once; cash payroll already includes its own grade.
    let cashGrade := JpTax.kouseiStd wages
    let combinedGrade := JpTax.kouseiStd (wages + value)
    let additionalBase := 12 * (combinedGrade - cashGrade)
    let due := additionalBase * 183 / 2000
    let event := s!"adult {index + 1}"
    let statute := "厚生年金保険法3(1)(iii),20,25,81(4),82(1); ordinary full-year mixed monthly remuneration"
    let charges := if due == 0 then [] else
      [flatCharge .sscEmployee "厚生年金保険料 (現金・現物合算差額, employee)" due event .social .entity statute additionalBase,
       flatCharge .sscEmployer "厚生年金保険料 (現金・現物合算差額, employer)" due event .social .employer statute additionalBase]
    let health := mixedTokyoHealth g.year age wages value profile event
    return (charges ++ health.1, s!"Regular mixed remuneration for {event}: pension grade JPY {cashGrade} on cash, JPY {combinedGrade} including assessed shares. Actual deductible payments on the shares are not assessed here." :: health.2)
  guard (value > 0 && age < 70 && TaxKernel.K.«employeeShareBenefit».int adult > 0 && -- 厚生年金保険法9: ordinary insured employment.
    (!(TaxKernel.K.«wages».has adult) || (adult.getObjValAs? Int "wages").toOption == some 0) &&
    (!(TaxKernel.K.«employeeShareScheme».has adult) || (adult.getObjValAs? Bool "employeeShareScheme").toOption == some false) &&
    !(TaxKernel.K.«jpPensionShareBonus».has adult))
  guard (TaxKernel.K.«soleRegularDirectSharesForTwelveMonths».bool profile)
  let healthCovered := TaxKernel.K.«ordinaryTokyoFullYearCareGradesConfirmed».bool profile && tokyoCalendarProfile g adult
  -- 厚生年金保険法3(1)(iii),20,25,81(4),82(1): national pension is independent of the health insurer.
  guard (healthCovered || TaxKernel.K.«ordinaryFullYearPensionGradesConfirmed».bool profile)
  -- 健康保険法3(5),40,46,156,160,160条の2,161; 厚生年金保険法3(1)(3),20,25,81,82: regular assessed remuneration, not an annual bonus.
  let health := JpTax.kenpoStd value
  let pension := JpTax.kouseiStd value
  let care := decide (40 ≤ age ∧ age < 65) -- 介護保険法9(2); 健康保険法156(1): only category 2 includes payroll care.
  let medicalLabel := if care then "健康・介護保険料" else "健康保険料"
  let supportLabel := if care then "健康・介護・支援金" else "健康・支援金"
  let earlyRate := tokyoMedicalCareBp g.year 1 care
  let lateRate := tokyoMedicalCareBp g.year 3 care
  let supportRate := tokyoSupportBp g.year 4
  -- 健康保険法156(1): assess the combined April health rate before settlement; pension is independent under 厚生年金保険法81,82.
  let periods : List (String × Int × Int × Int) :=
    [("厚生年金保険料", pension, 1830, 12)] ++ (if !healthCovered then [] else
    [(medicalLabel ++ " Jan-Feb", health, earlyRate, 2)] ++
    (if supportRate > 0 && (health * lateRate % 20000 != 0 || health * supportRate % 20000 != 0) then
      [(medicalLabel ++ " Mar", health, lateRate, 1), (supportLabel ++ " Apr-Dec", health, lateRate + supportRate, 9)]
     else [(medicalLabel ++ " Mar-Dec", health, lateRate, 10)] ++
       (if supportRate > 0 then [("子ども・子育て支援金 Apr-Dec", health, supportRate, 9)] else [])))
  let cash := (profile.getObjValAs? String "employeeSettlement").toOption == some "cashNoSpecialAgreement"
  let standalone := (profile.getObjValAs? Bool "onlyHealthPremiumOnMonthlyInvoices").toOption == some true
  let event := s!"adult {index + 1}"
  let statute := "厚生年金保険法3(1)(3),20,25,81,82; ordinary insured regular remuneration" ++
    (if healthCovered then "; 健康保険法3(5),40,46,156,160,161; 介護保険法9(2); Tokyo Kyokai Kenpo" else "") ++
    (if healthCovered && g.year == 2026 then "; 健康保険法160条の2" else "")
  let results := periods.map fun (label, grade, rate, months) =>
    let numerator := grade * rate
    let (employee, employer) := premiumShares numerator cash standalone
    let charges := employee.toList.map (fun due => flatCharge .sscEmployee (label ++ " (月例現物報酬, employee)") (due * months) event .social .entity statute (grade * months)) ++
      employer.toList.map (fun due => flatCharge .sscEmployer (label ++ " (月例現物報酬, employer)") (due * months) event .social .employer statute (grade * months))
    let notes := if numerator % 20000 == 0 then [] else
      [s!"{event}, {label}: JPY {halfYenText numerator} per side per month before settlement." ++
        (if employee.isNone then " Cash settlement or an agreement is needed to allocate integer yen."
         else if employer.isNone then " Employer allocation needs the insurer invoice." else " Ordinary cash settlement applied.")]
    (charges, notes)
  return (results.flatMap Prod.fst, results.flatMap Prod.snd ++ (if healthCovered then [] else
    [s!"Regular direct shares for {event}: only the confirmed national pension is assessed. Health coverage, insurer and other charges are not determined by the pension grade."]))

private def withShareInsurance (m : GlobalModel) : GlobalModel :=
  let socialFamily : Family :=
    { name := "social insurance on in-kind remuneration", covers := [],
      run := fun args g _ => pensionAwardCharges g ++ (awardAdults g).zipIdx.flatMap fun (adult, index) =>
        ((monthlyShareResult? g adult index (args.contains "--oecd")).getD ([], [])).1 ++ (healthAwardResult g adult index).1 }
  { m with families := m.families ++ [socialFamily],
           unsupported := fun args g => m.unsupported args g ++
             ((awardAdults g).zipIdx.flatMap fun (adult, index) => employerDCDiagnostics g.year adult index) ++
             -- 健康保険法3(5),(6),46,161; 厚生年金保険法3(1)(iii),(iv),25: the annual value alone does not classify noncash pay.
             (if (awardAdults g).any (fun adult => TaxKernel.K.«employeeShareBenefit».int adult > 0 &&
                 !TaxKernel.K.«jpMonthlySharePay».has adult && !TaxKernel.K.«jpPensionShareBonus».has adult) then
               ["Employee share benefit: employee and employer social insurance is unassessed on this benefit, not determined to be zero. If shares were paid for work, supply payment frequency, final insurance valuation, coverage and assessed grade or bonus month. Use jpMonthlySharePay for twelve regular direct payments or jpPensionShareBonus for a single annual direct award; the tax benefit amount alone does not identify either case."] else []) ++
             (if (awardAdults g).any (fun adult => TaxKernel.K.«jpPensionShareBonus».has adult && (pensionAward? adult).isNone) then
               ["Annual in-kind pension award uncomputed for an incomplete or conflicting record. Supply a single direct award for work, outside cash wages and the only bonus that month; ordinary nonexempt type-1 pension coverage for the payable month, no pension fund or multi-employer allocation, the final statutory in-kind value and month."] else []) ++
             ((awardAdults g).zipIdx.filterMap fun (adult, index) => do
               let award ← pensionAward? adult
               guard award.employee.isNone
               return s!"Annual in-kind pension bonus (adult {index + 1}, month {award.month}), standard JPY {award.standard}: JPY {award.premium} total, JPY {award.premium / 2}.50 per side before settlement. The cash collection method or agreement is not confirmed; no whole-yen allocation is booked.") ++
             (if (awardAdults g).any (fun adult => (pensionAward? adult).isSome) then
               ["Annual direct-share pension assessment does not establish Tokyo health coverage or the remaining fiscal health cap. Health requires the separate tokyoHealth facts. Employer pension-based childcare, employment insurance and the amount actually paid for an income-tax deduction are outside this profile."] else []) ++
             ((awardAdults g).zipIdx.flatMap fun (adult, index) => (healthAwardResult g adult index).2) ++
             ((awardAdults g).zipIdx.flatMap fun (adult, index) => ((monthlyShareResult? g adult index (args.contains "--oecd")).getD ([], [])).2) ++
             (if (awardAdults g).any (fun adult => TaxKernel.K.«wages».int adult > 0 && TaxKernel.K.«employeeShareBenefit».int adult > 0 &&
                   !TaxKernel.K.«jpMonthlySharePay».has adult && !TaxKernel.K.«jpPensionShareBonus».has adult && !TaxKernel.K.«employeeShareScheme».bool adult) then
               ["The cash payroll subtotal is not a pension assessment on the combined cash and share remuneration. For ordinary monthly mixed pay supply jpMonthlySharePay with regularCashAndDirectSharesForTwelveMonths, ordinaryFullYearPensionGradesConfirmed and finalAnnualInKindValueYen."] else []) ++
             (if (awardAdults g).zipIdx.any (fun (adult, index) => TaxKernel.K.«regularCashAndDirectSharesForTwelveMonths».bool (adult.getObjValD TaxKernel.K.«jpMonthlySharePay».name) &&
                 (monthlyShareResult? g adult index (args.contains "--oecd")).isNone) then
               ["Mixed-pay pension unassessed: confirm a single ordinary insured workplace under age 70, stable cash and combined grades for twelve months, positive cash wages and direct regular share remuneration at its final in-kind value; not a bonus or option."] else []) ++
             (if (awardAdults g).any (fun adult => TaxKernel.K.«jpMonthlySharePay».has adult && !TaxKernel.K.«regularCashAndDirectSharesForTwelveMonths».bool (adult.getObjValD TaxKernel.K.«jpMonthlySharePay».name)) then
               ["Monthly direct-share pension requires ordinary full-year insured employment under age 70 and stable assessed grades (ordinaryFullYearPensionGradesConfirmed), or the existing full-year Tokyo health and pension profile. Sole regular pay must be twelve direct awards at final in-kind values. Tokyo Kyokai Kenpo health and care require separate confirmation, with unchanged care status (payroll care from age 40 to under 65). Incomplete eligibility records are unassessed. Municipal care, employment insurance, the employer pension-based childcare levy and actual deductible payments are outside this profile."] else []) }

def model (m : GlobalModel) : GlobalModel := withShareInsurance (wrap rules25 disp25 m)
def dated (d : DatedModel) : DatedModel :=
  let wrapped := wrapDated rules25 rules26 disp25 disp26 d
  { wrapped with base := withShareInsurance wrapped.base, years := wrapped.years.map withShareInsurance }

end JpGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : JpGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : JpGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : JpGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : JpGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : JpGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : JpGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard JpGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard JpGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (JpGlobal.HouseholdConcepts.arr (JpGlobal.HouseholdConcepts.hhJ (JpGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (JpGlobal.HouseholdConcepts.num a "selfEmployment", JpGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (JpGlobal.HouseholdConcepts.arr (JpGlobal.HouseholdConcepts.hhJ (JpGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (JpGlobal.HouseholdConcepts.num a "selfEmployment", JpGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (JpGlobal.HouseholdConcepts.arr (JpGlobal.HouseholdConcepts.hhJ (JpGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (JpGlobal.HouseholdConcepts.num a "selfEmployment", JpGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end
