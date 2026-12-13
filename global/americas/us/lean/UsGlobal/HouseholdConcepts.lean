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

namespace UsGlobal.HouseholdConcepts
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

/-- Alias targets the 1.x US model reads (written by `.alias`), not in the input registry: declared here
(`registered := false`). -/
def investmentInterestPaidKey : TaxKernel.InputKey := ⟨"investmentInterestPaid", .amount, "USD / year", .zero, false⟩
def ownQualifiedTuitionKey : TaxKernel.InputKey := ⟨"ownQualifiedTuition", .amount, "USD / year", .zero, false⟩

/-- The child's investment income as one amount, split by `childLine` into dividends (the child's own dividends, up to
the amount) and interest (the rest): a split target, not an input key; declared here (`registered := false`). -/
def interestDividendsSplitKey : TaxKernel.InputKey := ⟨"interest+dividends", .amount, "split target: dividends then interest", .zero, false⟩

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

/-! ## Optional transfer-record rewrites -/

structure TransferRule where
  key : TaxKernel.InputKey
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

end UsGlobal.HouseholdConcepts

namespace UsGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## United States (federal; uscode.house.gov, ecfr.gov, Rev. Proc. 2024-40, Rev. Proc. 2025-32, P.L. 119-21) -/

/-- 26 U.S.C. § 61 (a) (1); Treas. Reg. § 1.61-21 (a) (1), (d) (2) (iii): annual lease value table by the car's fair market value (0 when no car value is provided). -/
def usAlv (fmv : Int) : Int :=
  if fmv ≤ 0 then 0
  else if fmv < 26000 then 600 + 250 * (pos fmv / 1000)
  else if fmv < 60000 then 7250 + 500 * ((fmv - 26000) / 2000)
  else fmv / 4 + 500

/-- 26 U.S.C. § 163 (h) (3) (F) (i) (II); P.L. 119-21 § 70108: interest on acquisition indebtedness up to $750,000. -/
def usQri (interest balance : Int) : Int :=
  let i := pos interest
  let b := pos balance
  if b > 750000 then i * 750000 / b else i

/-! model review, 2 Dec 2026. Income stated on a child under the ordinary income keys `dividends`, `interest` or
`unearnedIncome` (before: read by no rule, so the income was untaxed; only `childInvestmentIncome` was read). One rule
set per child: the first of the three keys present leads and takes the child's whole investment income. -/
def kidKeys : List String := ["dividends", "interest", "unearnedIncome"]
def kidLead (c : Json) (k : String) : Bool := (kidKeys.find? (fun q => has c q)) == some k
def kidDiv (c : Json) : Int := max 0 (TaxKernel.K.«dividends».int c)
def kidOrd (c : Json) : Int := max 0 (TaxKernel.K.«interest».int c) + max 0 (TaxKernel.K.«unearnedIncome».int c)
def kidAll (c : Json) : Int := kidDiv c + kidOrd c
/-- 26 U.S.C. § 1 (g): net unearned income (unearned income above twice the § 63 (c) (5) (A) amount: 2 × $1,350) of a child
under 19 is taxed at the parent's rate; the qualified-dividend part of it is the same share as dividends are of the
whole (§ 1 (g) (3), (h)). Below: the first $1,350 is covered by the dependant's standard deduction (ordinary income
first), the next $1,350 is taxed at the child's rate (10 % on ordinary income, 0 % on qualified dividends). -/
def usNui (c : Json) : Int := max 0 (kidAll c - 2700)
def usNuiDiv (c : Json) : Int := if kidAll c ≤ 0 then 0 else usNui c * kidDiv c / kidAll c
def kidRulesFor (k : TaxKernel.InputKey) : List Rule := [
  { key := k, who := .child, name := "Unearned income of a child up to twice the threshold",
    statute := "26 U.S.C. § 63 (c) (5) (dependant's standard deduction $1,350 against unearned income), § 1 (g) (4) (the next $1,350 at the child's rate), § 1 (h) (qualified dividends at 0 % in that zone); Rev. Proc. 2025-32 § 2.02",
    taxable := fun c _ => if kidLead c k.name && TaxKernel.K.«age».int c < 19 then min (kidOrd c) 2700 else 0,
    acts := [.scale "Income tax of the child on unearned income" [(0, 0), (1350, 1000), (2700, 0)] 10000] },
  { key := k, who := .child, name := "Unearned income of a child taxed at the parent's rate",
    statute := "26 U.S.C. § 1 (g) (1), (3), (4) (net unearned income of a child under 19 above $2,700 taxed at the parent's rate)",
    taxable := fun c _ => if kidLead c k.name && TaxKernel.K.«age».int c < 19 then usNui c - usNuiDiv c else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := k, who := .child, name := "Qualified dividends of a child taxed at the parent's rate",
    statute := "26 U.S.C. § 1 (g) (1), (3), (h) (the dividend share of the net unearned income, at the parent's capital-gain rate)",
    taxable := fun c _ => if kidLead c k.name && TaxKernel.K.«age».int c < 19 then usNuiDiv c else 0, acts := [.add TaxKernel.K.«dividends» .pit] },
  { key := k, who := .child, name := "Income tax of an adult child on investment income",
    statute := "26 U.S.C. §§ 1, 61 (a) (4), (7) (an adult child is taxed on their own return)",
    taxable := fun c _ => if kidLead c k.name && (TaxKernel.K.«age».int c ≥ 19) then kidAll c else 0, acts := [.own interestDividendsSplitKey] } ]
def kidRules : List Rule := kidRulesFor TaxKernel.K.«dividends» ++ kidRulesFor TaxKernel.K.«interest» ++ kidRulesFor TaxKernel.K.«unearnedIncome»

def rules25 : List Rule := kidRules ++ [
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Net profit from business (Schedule C)",
    statute := "26 U.S.C. §§ 61 (a) (2), 162 (a) (gross income from business less ordinary and necessary expenses), § 1402 (a) (self-employment income); 26 U.S.C. §§ 32 (a), (c) (2) (A) (ii), 24 (d), 6401 (b) (refundable earned income and additional child tax credits on earned income)",
    taxable := fun a _ => let r := TaxKernel.K.«businessRevenue».int a; pos (r - TaxKernel.K.«businessCosts».int a), acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Income tax and FICA on severance pay",
    statute := "26 U.S.C. §§ 61 (a) (1), 3121 (a), 3401 (a) (severance pay is wages for income tax and FICA); 26 U.S.C. §§ 32 (a), (c) (2) (A) (i), 24 (d), 6401 (b) (refundable earned income and additional child tax credits on earned income)",
    taxable := fun a _ => TaxKernel.K.«terminationPayment».int a, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Distribution from a retirement account",
    statute := "26 U.S.C. §§ 402 (a), 408 (d) (1) (distributions are income when received), § 72 (t) (additional tax before age 59 1/2)",
    taxable := fun a _ => TaxKernel.K.«retirementLumpSum».int a, acts := [.alias TaxKernel.K.«iraDistributions»] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Employer contributions to a defined contribution plan",
    statute := "26 U.S.C. §§ 402(a), (b)(1), 83(a), 3121(a), (a)(5)(A), 415(c)(1)(A)-(B): employer funding is copied as a plan-allocation fact; when employerPlanVestedNonexempt is true and not corrected in trust, excess above the § 415(c) limit is included in income and FICA wages under §§ 402(b)(1), 83(a), 3121(a); otherwise no wage inclusion is inferred without separate distribution/vesting facts",
    -- IRS Rev.Proc.2021-30 section6.06(2): "placed in a separate account ... not allocated ... any participant".
    -- The flag declares an eligible completed pure-employer correction, with no employee-source distribution.
    taxable := fun a _ => if TaxKernel.K.«employerPlanExcessCorrectedInTrust».bool a
      && TaxKernel.K.«deferrals401k».int a ≤ 0 && TaxKernel.K.«deferrals457b».int a ≤ 0 && TaxKernel.K.«afterTaxPlanContributions».int a ≤ 0
      then 0 else TaxKernel.K.«employerPensionContribution».int a, acts := [.alias TaxKernel.K.«employerPlanContributions»] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Personal use of an employer-provided automobile",
    statute := "26 U.S.C. §§ 61 (a) (1), 3121 (a); Treas. Reg. § 1.61-21 (a) (1), (d) (annual lease value by fair market value; fuel not included); 26 U.S.C. §§ 32 (a), (c) (2) (A) (i), 24 (d), 6401 (b) (refundable earned income and additional child tax credits on earned income)",
    taxable := fun a _ => usAlv (TaxKernel.K.«companyCarListPrice».int a), acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Property transferred in connection with services",
    statute := "26 U.S.C. § 83 (a) (value less amount paid is wages when the property vests or the option is exercised), § 3121 (a); §§ 421 (a), 422 (incentive stock options: no income at exercise); 26 U.S.C. §§ 32 (a), (c) (2) (A) (i), 24 (d), 6401 (b) (refundable earned income and additional child tax credits on earned income)",
    taxable := fun a _ => if TaxKernel.K.«employeeShareScheme».bool a then 0 else TaxKernel.K.«employeeShareBenefit».int a, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Income tax and self-employment tax on farm profit",
    statute := "26 U.S.C. §§ 61, 162, 1402 (a) (net farm profit is self-employment income, Schedule F); 26 U.S.C. §§ 32 (a), (c) (2) (A) (ii), 24 (d), 6401 (b) (refundable earned income and additional child tax credits on earned income)",
    taxable := fun a _ => TaxKernel.K.«farmIncome».int a, acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«homeLoanInterest», who := .household, name := "Qualified residence interest",
    statute := "26 U.S.C. § 163 (h) (2) (D), (3) (F) (i) (II); P.L. 119-21 § 70108 (interest on acquisition indebtedness of the principal residence up to $750,000, itemized)",
    taxable := fun h _ => usQri (TaxKernel.K.«homeLoanInterest».int h) (TaxKernel.K.«homeLoanBalance».int h), acts := [.alias TaxKernel.K.«mortgageInterest»] },
  { key := TaxKernel.K.«investmentLoanInterest», who := .household, name := "Investment interest",
    statute := "26 U.S.C. § 163 (d) (deductible up to net investment income, the rest carried forward)",
    taxable := fun h _ => TaxKernel.K.«investmentLoanInterest».int h, acts := [.alias investmentInterestPaidKey] },
  { key := TaxKernel.K.«tuitionPaid», who := .household, name := "Education credits",
    statute := "26 U.S.C. § 25A (American opportunity and lifetime learning credits on qualified tuition)",
    taxable := fun h _ => TaxKernel.K.«tuitionPaid».int h, acts := [.alias ownQualifiedTuitionKey] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Unearned income of a child up to twice the threshold",
    statute := "26 U.S.C. § 63 (c) (5) (dependant's standard deduction $1,350 against unearned income), § 1 (g) (4) (the next $1,350 at the child's rate); Rev. Proc. 2024-40 § 3.02, Rev. Proc. 2025-32 § 2.02",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 19 then min (TaxKernel.K.«childInvestmentIncome».int c) 2700 else 0,
    acts := [.scale "Income tax of the child on unearned income" [(0, 0), (1350, 1000), (2700, 0)] 10000] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Unearned income of a child taxed at the parent's rate",
    statute := "26 U.S.C. § 1 (g) (net unearned income of a child under 19 above $2,700 taxed at the parent's rate)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 19 then pos (TaxKernel.K.«childInvestmentIncome».int c - 2700) else 0,
    acts := [.add TaxKernel.K.«interest» .pit] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Income tax of an adult child on investment income",
    statute := "26 U.S.C. §§ 1, 61 (a) (4) (an adult child is taxed on their own return)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 19 then 0 else TaxKernel.K.«childInvestmentIncome».int c,
    acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own income tax and FICA on earnings",
    statute := "26 U.S.C. §§ 1, 63 (c) (5) (dependant's standard deduction: earned income plus $450), § 3101",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c && TaxKernel.K.«age».int c < 18 then 0 else TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own income tax on wages from a parent",
    statute := "26 U.S.C. § 63 (c) (5); § 3121 (b) (3) (A) (services of a child under 18 for a parent are not employment for FICA)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c && TaxKernel.K.«age».int c < 18 then TaxKernel.K.«childEarnings».int c else 0, acts := [.ownPit TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Wages paid to the child deducted from the parent's business",
    statute := "26 U.S.C. § 162 (a) (1) (reasonable compensation for services actually rendered), § 1402 (a)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c then TaxKernel.K.«childEarnings».int c else 0, acts := [.sub TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Lodging provided by the employer",
    statute := "26 U.S.C. § 61 (a) (1), Treas. Reg. § 1.61-21 (b) (fair market value is wages), § 3121 (a); § 119 (lodging on the business premises as a condition of employment excluded, not applied); 26 U.S.C. §§ 32 (a), (c) (2) (A) (i), 24 (d), 6401 (b) (refundable earned income and additional child tax credits on earned income)",
    taxable := fun a _ => TaxKernel.K.«employerHousingValue».int a, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«taxFavouredAccountIncome», who := .household, name := "Income arising in a Roth IRA, drawn as a qualified distribution (interest)",
    statute := "26 U.S.C. § 408A (d) (1) (a qualified distribution from a Roth IRA is not includible in gross income), (d) (2) (B) (not within the 5-taxable-year period from the first contribution)",
    taxable := fun h _ => 0 - min (pos (TaxKernel.K.«taxFavouredAccountIncome».int h)) (pos (TaxKernel.K.«interest».int h)), acts := [.add TaxKernel.K.«interest» .income] },
  { key := TaxKernel.K.«taxFavouredAccountIncome», who := .household, name := "Income arising in a Roth IRA, drawn as a qualified distribution (dividends)",
    statute := "26 U.S.C. § 408A (d) (1) (a qualified distribution from a Roth IRA is not includible in gross income), (d) (2) (B) (not within the 5-taxable-year period from the first contribution)",
    taxable := fun h _ => 0 - min (pos (TaxKernel.K.«taxFavouredAccountIncome».int h - pos (TaxKernel.K.«interest».int h))) (pos (TaxKernel.K.«dividends».int h)), acts := [.add TaxKernel.K.«dividends» .income] },
  { key := TaxKernel.K.«taxFavouredAccountContribution», who := .adult, name := "Individual contribution to a health savings account",
    statute := "26 U.S.C. § 223(a), (b) (own cash contribution of an eligible individual deductible within monthly limits); IRS Publication 969 (2025)",
    taxable := fun a _ => pos (TaxKernel.K.«taxFavouredAccountContribution».int a), acts := [.copy TaxKernel.K.«hsaContributions»] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := TaxKernel.K.«buyerConnected», name := "Sale to a related person",
    statute := "26 U.S.C. § 267 (a) (1), (b) (no loss allowed on a sale to a related person; the price is kept)",
    rw := connectedRw (-1) true },
  { key := TaxKernel.K.«acquiredBy», name := "Basis of property acquired by gift, from a decedent or from a spouse",
    statute := "26 U.S.C. § 1014 (a) (fair market value at death), § 1015 (a) (gift: the donor's basis), § 1041 (b) (spouse: the transferor's basis)",
    rw := basisRw false true false },
  { key := TaxKernel.K.«donatedToCharity», name := "Contribution of appreciated property to a charity",
    statute := "26 U.S.C. § 170 (a), (e) (1) (A), § 1222 (3) (fair market value deducted for property held more than 1 year, limited to basis otherwise; the gift realises no gain), § 170 (b) (1) (C); P.L. 119-21 § 70425 (0.5 % AGI floor from 2026)",
    rw := fun d => charityRw true (!TaxKernel.K.«heldMonths».has d || TaxKernel.K.«heldMonths».int d > 12) d } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard usAlv 0 == 0
#guard usAlv 40000 == 10750
#guard usAlv 25500 == 6850
#guard usAlv 80000 == 20500
#guard usQri 60000 1500000 == 30000
#guard usQri 8000 250000 == 8000

end UsGlobal.HouseholdConcepts

namespace UsGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m

end UsGlobal.HouseholdConcepts
