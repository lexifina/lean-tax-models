import TaxKernel.Global
import TaxKernel.Global2.MultiYear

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

namespace VnGlobal.HouseholdConcepts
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
  | add (field : String) (heads : Heads)
  /-- Separate in-kind employment income with the insured cash-wage base retained. -/
  | nonContributoryWages
  | deduct
  | flat (name : String) (rateBp : Int)
  | scale (name : String) (bands : List (Int × Int)) (multBp : Int)
  | spread (field : String) (n : Int)
  | credit (name : String) (rateBp : Int) (cap : Int) (refundable : Bool)
  | own (field : String)
  /-- the child's own return, income tax only -/
  | ownPit (field : String)
  | alias (key : String)
  /-- the concept's own value (any JSON) passed to the model's household or person input `field` -/
  | copy (field : String)
  /-- a couple taxed as two single persons: the first adult with the children and the household's other income,
  the second adult alone -/
  | separate
  /-- a separate levy at a flat rate under heading `o`, borne by `bearer` -/
  | levy (o : Oecd) (bearer : Bearer) (level : Level) (name : String) (rateBp : Int)
  /-- subtract the part from adult 1's `field` (an expense of the parent's business), headings `heads` -/
  | sub (field : String) (heads : Heads)
  /-- taxed separately at the person's average income-tax rate on the year's other income -/
  | average (name : String)
  deriving Inhabited

structure Rule where
  key : String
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
  key : String
  name : String
  statute : String
  /-- the disposal as the statute reads it (`none`: no disposal for the tax) and an amount added to `charitable` -/
  rw : Json → Option Json × Int

/-! ## Generic part -/

def hhJ (g : CanonGlobal) : Json := g.household.raw

def withHh (g : CanonGlobal) (h : Json) : CanonGlobal :=
  match parseCanon h with
  | .ok c => { g with household := c, raw := if has g.raw "household" then g.raw.setObjVal! "household" h else h }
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
  let w := min x (pos (num a "wages"))
  let s := min (x - w) (pos (num a "selfEmployment"))
  let p := min (x - w - s) (pos (num a "pension"))
  addI (addI (addI a "wages" (-w)) "selfEmployment" (-s)) "pension" (-p)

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
  isum (((arr g.raw "incomes").filter (fun j => kindName (str j "kind") == kindName k && !flag j "foreign")).map
    (fun j => pos (num j "amount")))

/-- Reduce the domestic income records of a kind by `d`, record by record. -/
def cutIncomes (g : CanonGlobal) (k : String) (d : Int) : CanonGlobal :=
  if d ≤ 0 then g else
  let (ys, _) := (arr g.raw "incomes").foldl (fun (acc : List Json × Int) j =>
    let (out, left) := acc
    if left > 0 && kindName (str j "kind") == kindName k && !flag j "foreign" then
      let c := min left (pos (num j "amount"))
      (out ++ [setI j "amount" (num j "amount" - c)], left - c)
    else (out ++ [j], left)) ([], d)
  { g with incomes := ys.map parseIncome, raw := g.raw.setObjVal! "incomes" (Json.arr ys.toArray) }

/-- Deduct `x` from the incomes `fs` of adult `i` in order, each at most what it brings into the base. -/
def deductOn (g : CanonGlobal) (i : Nat) (fs : List String) (x : Int) : CanonGlobal :=
  (fs.foldl (fun (acc : CanonGlobal × Int) f =>
    let (g, left) := acc
    if left ≤ 0 then acc else
    let (n, r) := fieldRate f
    let h := hhJ g
    let isInc := n.startsWith "incomes:"
    let held := pos (if isInc then incAmt g ((n.splitOn ":").getD 1 "")
      else if adultFields.contains n then num ((arr h "adults").getD i Json.null) n else num h n)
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
             consumption := [], raw := if has g.raw "household" then raw.setObjVal! "household" hc else hc }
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
             consumption := [], raw := if has g.raw "household" then raw.setObjVal! "household" hc else hc }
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
  | .nonContributoryWages =>
    -- Law103/2025 art21(1), Law109/2025 art8(2): contributions actually borne.
    -- Law41/2024 art31(1)(b): separate third-party rent is not contractual regular cash pay.
    let h' := mapIdx h "adults" ai (fun a =>
      if has a "vnContributoryWages" then a
      else setI a "vnContributoryWages" (num a "wages"))
    let g' := withHh g (addTo h' ai "wages" x)
    { st with g := g', out := st.out ++ delta m args g g' .pit r.name r.statute x }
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
    let gc := childLine g i (num person "age") field x
    let cs := (chargesOf m args gc).filter (Heads.income.sel)
    let cs := (cs.filter (fun c => c.due != 0)).map (fun c => { c with tax := s!"{r.name}: {c.tax}", event := s!"child {i + 1}" })
    { st with out := st.out ++ cs }
  | .ownPit field =>
    let gc := childLine g i (num person "age") field x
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
    match arr h "adults" with
    | a0 :: a1 :: _ =>
      let g1 := withHh g ((h.setObjVal! "adults" (Json.arr #[a0])).setObjVal! "married" (Json.bool false))
      let g2 := soloLine g a1
      { st with out := st.out ++ deltaCs (chargesOf m args g1 ++ chargesOf m args g2) (chargesOf m args g) r.name r.statute x }
    | _ => st
  | .levy o br lv name rate =>
    let t := bp x rate
    if t == 0 then st else
    { st with out := st.out ++ [flatCharge o name t (level := lv) (bearer := br) (statute := r.statute) (base := x)] }
  | .average name =>
    let a0 := (arr h "adults").getD ai Json.null
    let inc := pos (num a0 "wages" + num a0 "selfEmployment" + num a0 "pension")
    let t := if inc == 0 then 0 else x * pos (pitOf (chargesOf m args g)) / inc
    if t == 0 then st else { st with out := st.out ++ [flatCharge .pit name t (statute := r.statute) (base := x)] }
  | .sub field hd =>
    let g' := withHh g (mapIdx h "adults" ai (fun a => addI a field (-(min x (pos (num a field))))))
    { st with g := g', out := st.out ++ delta m args g g' hd r.name r.statute x }

def people (r : Rule) (h : Json) : List (Nat × Json) :=
  match r.who with
  | .adult => (arr h "adults").zipIdx.map (fun (a, i) => (i, a))
  | .child => (arr h "children").zipIdx.map (fun (a, i) => (i, a))
  | .household => [(0, h)]

def runRule (m : GlobalModel) (args : List String) (h0 : Json) (st : St) (r : Rule) : St :=
  (people r h0).foldl (fun st (i, p) =>
    if !has p r.key then st else
    let x := r.taxable p h0
    if x == 0 then st else r.acts.foldl (runAct m args r i p x) st) st

def dispOf (g : CanonGlobal) : List Json := arr g.raw "disposals"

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
  let g1 := { g with disposals := ds1, raw := g.raw.setObjVal! "disposals" (Json.arr ys.toArray) }
  let g' := if chr == 0 then g1 else withHh g1 (addI (hhJ g1) "charitable" chr)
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
      let person := if r.who == .adult then (arr h0 "adults").getD i Json.null else h0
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

/-- A line without the concept keys: the family books nothing. -/
theorem family_none (m : GlobalModel) (rs : List Rule) (ds : List DispRule) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : present rs ds g = false) : (family m rs ds).run args g prev = [] := by
  simp [family, h]

def wrap (rs : List Rule) (ds : List DispRule) (m : GlobalModel) : GlobalModel :=
  if rs.isEmpty && ds.isEmpty then m else { m with families := m.families ++ [family m rs ds] }

/-- The model of each year with its year's rules (2025 rules before 2026). -/
def wrapDated (r25 r26 : List Rule) (d25 d26 : List DispRule) (d : DatedModel) : DatedModel :=
  { base := wrap r25 d25 d.base,
    years := d.years.map (fun m => if (m.year.toNat?.getD 2026) ≥ 2026 then wrap r26 d26 m else wrap r25 d25 m) }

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
  if !flag d "buyerConnected" || !has d "marketValueAtDisposal" then (some d, 0) else
  let mv := num d "marketValueAtDisposal"
  let p := num d "proceeds"
  let p' := if belowBp < 0 then p else if belowBp == 0 || p < bp mv belowBp then mv else p
  let p' := if lossOut && p' < num d "cost" + num d "costs" then num d "cost" + num d "costs" else p'
  (some (setI d "proceeds" p'), 0)

/-- The cost of an asset received by gift or on death: its value then (`mv`) or the transferor's cost (`carry`). -/
def basisRw (gift inh spouse : Bool) (d : Json) : Option Json × Int :=
  let k := str d "acquiredBy"
  let carry := (k == "gift" && !gift) || (k == "inheritance" && !inh) || (k == "spouseGift" && !spouse)
  let mvB := (k == "gift" && gift) || (k == "inheritance" && inh) || (k == "spouseGift" && spouse)
  if carry && has d "priorOwnerCost" then (some (setI d "cost" (num d "priorOwnerCost")), 0)
  else if mvB && has d "valueWhenAcquired" then (some (setI d "cost" (num d "valueWhenAcquired")), 0)
  else (some d, 0)

/-- A gift to a charity: no disposal when `noGain`; `deductMv`: its value is a gift to charity (`charitable`). -/
def charityRw (noGain deductMv : Bool) (d : Json) : Option Json × Int :=
  if !flag d "donatedToCharity" then (some d, 0) else
  let v := num d "proceeds"
  ((if noGain then none else some d), if deductMv then v else min v (num d "cost"))

/-- The disposal flag the model already reads for the same fact (`k`), set to true. -/
def flagRw (k : String) (d : Json) : Option Json × Int := (some (d.setObjVal! k (Json.bool true)), 0)

/-- A gift to a charity: no disposal when `noGain`; deduction `mode` 0 none, 1 the lower of cost and value, 2 value. -/
def charityRw2 (noGain : Bool) (mode : Nat) (d : Json) : Option Json × Int :=
  if !flag d "donatedToCharity" then (some d, 0) else
  let v := num d "proceeds"
  ((if noGain then none else some d), if mode == 2 then v else if mode == 1 then min v (num d "cost") else 0)

/-! ## Optional transfer-record rewrites -/

structure TransferRule where
  key : String
  name : String
  statute : String
  rw : CanonGlobal → List Json → List Json

/-- Apply each qualifying transfer fact to the records of one estate or donor. -/
def transferFamily (m : GlobalModel) (ts : List TransferRule) : Family :=
  { name := "transfer concepts (optional inputs)", covers := [], run := fun args g _ =>
    let xs := arr g.raw "transfers"
    let used := ts.filter (fun r => xs.any (fun j => has j r.key))
    -- f29 correction (2026-11-26): on a line whose transfers the base model does not read (a flat line without
    -- `schema`: `g.transfers` is empty while the raw line has records) the rewritten list was taxed against nothing:
    -- a charge of the whole inheritance tax under the allowance's name. No allowance without the charge it reduces.
    if g.entity == .company || used.isEmpty || g.transfers.length != xs.length then [] else
      let ys := ts.foldl (fun acc r => if acc.any (fun j => has j r.key) then r.rw g acc else acc) xs
      if ys == xs then [] else
        let g1 := { g with transfers := ys.map parseTransfer }
        let g' := { g1 with raw := g.raw.setObjVal! "transfers" (Json.arr ys.toArray) }
        delta m args g g' .every (String.intercalate ", " (used.map (·.name)))
          (String.intercalate "; " (used.map (·.statute))) 0 }

def wrapTransfer (ts : List TransferRule) (m : GlobalModel) : GlobalModel :=
  if ts.isEmpty then m else { m with families := m.families ++ [transferFamily m ts] }

def wrapTransferDated (t25 t26 : List TransferRule) (d : DatedModel) : DatedModel :=
  let d' := { d with base := wrapTransfer t25 d.base }
  { d' with years := d.years.map (fun m =>
      if (m.year.toNat?.getD 2026) >= 2026 then wrapTransfer t26 m else wrapTransfer t25 m) }

end VnGlobal.HouseholdConcepts

namespace VnGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Viet Nam (2025: Law on PIT 04/2007/QH12, Circular 40/2021/TT-BTC, Circular 111/2013/TT-BTC; 2026: Law on PIT 109/2025/QH15, Law 09/2026/QH16, Decrees 68/2026/NĐ-CP, 141/2026/NĐ-CP, 253/2026/NĐ-CP; congbao.chinhphu.vn) -/

def vnClass (a : Json) : String :=
  let vnLocalClass := str a "vnBusinessActivity"
  if vnLocalClass != "" then vnLocalClass else str a "businessActivity"

/- 2025 consolidated PIT Law 103/VBHN-VPQH art. 10(3):
"Phân phối, cung cấp hàng hóa: 0,5%"; "Dịch vụ, xây dựng không bao thầu nguyên vật liệu: 2%";
"Sản xuất, vận tải, dịch vụ có gắn với hàng hóa, xây dựng có bao thầu nguyên vật liệu: 1,5%";
"Hoạt động kinh doanh khác: 1%". These correspond to 50/200/150/100 basis points below. -/
def vnRate25 (a : Json) : Int :=
  match vnClass a with
  | "goods" => 50
  | "services" | "profession" => 200
  | "productionTransport" => 150
  | "other" => 100
  | _ => 0

/- 2026 PIT Law 109/2025 art. 7(3)(đ): "Hoạt động cung cấp sản phẩm và dịch vụ nội dung
thông tin số về giải trí, trò chơi điện tử, phim số, ảnh số, nhạc số, quảng cáo số: thuế suất 5%".
Decree 141/2026 art. 1(1) substitutes "01 tỷ đồng"; Law 109 art. 7(3) limits the elective
turnover route to annual revenue "đến 03 tỷ đồng". -/
def vnRate26 (a : Json) : Int :=
  if vnClass a == "digitalContent" then 500 else vnRate25 a

/-- Additional gross receipts of this adult's self-employment, expressly declared
outside businessRevenue and in the same statutory activity class. This is a
receipt declaration, not an inference from the generic net-income amount.
Both gross inputs must be nonnegative integers; businessCosts covers the combined
annual business. Mixed activities need separate class-specific records.
2025 PIT103/VBHN-VPQH (27 August 2025) art10(2): "Doanh thu là toàn bộ tiền
bán hàng, tiền gia công, tiền hoa hồng, tiền cung ứng dịch vụ"; art10(3)(b):
"Dịch vụ, xây dựng không bao thầu nguyên vật liệu: 2%".
Official PDF: https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2025/8/46034/58648-1-20251283-1284103-vbhn-vpqh.pdf
SHA256 e100928c3706b516a1521fedcc14b6f3cb68a14d29d10287842dec9fcdd1078b.
2026 Law109/2025 art7(2)(a),(3)(a): "doanh thu của hàng hóa, dịch vụ bán ra";
"Doanh thu tính thuế ... phần doanh thu vượt trên mức quy định".
Official Law109 PDF (Gazette 22 January 2026): https://congbaocdn.chinhphu.vn/180507251028987904/2026/1/24/109signed-17692403594311667615452.pdf
SHA256 051955b8e3a4d53279736573e7ee3f258b4d973341b23abb473f3054161c74db.
Decree141/2026 (29 April 2026) art1(1): "500 triệu đồng" becomes "01 tỷ đồng";
art3: "có hiệu lực thi hành từ ngày 01 tháng 01 năm 2026".
Official PDF: https://congbaocdn.chinhphu.vn/180507251028987904/2026/5/14/469455-1778231931_v1_1778720623_signed.pdf
SHA256 5336a6dcbffc1a6ddff8e2629033dd0b02867f2d6ec12f7e9d2b69c237fac50f. -/
def vnSeparateRevenue (a : Json) : Option Int :=
  match (a.getObjValAs? Int "businessRevenue").toOption,
        (a.getObjValAs? Int "vnSeparateSelfEmploymentRevenue").toOption with
  | some r, some s => if r >= 0 && s >= 0 then some s else none
  | _, some _ => none
  | some r, none =>
    let s := num a "selfEmployment"
    let c := pos (num a "businessCosts")
    if r >= 0 && s > 0 && s > pos (r - c) && vnClass a != "" then some s else none
  | none, none => none

def vnRevenue (a : Json) : Int :=
  num a "businessRevenue" + (vnSeparateRevenue a).getD 0

def vnHasCosts (a : Json) : Bool :=
  match a.getObjVal? "businessCosts" with
  | .ok (.num _) => num a "businessCosts" >= 0
  | _ => false

def vnCite (y26 : Bool) (c25 c26 : String) : String := if y26 then c26 else c25

def vn26Turnover (a : Json) : Bool :=
  let r := vnRevenue a
  r > 1000000000 && r ≤ 3000000000 && flag a "simplifiedRegime"

def vn26ProfitRate (r : Int) : Int :=
  if r ≤ 3000000000 then 1500 else if r ≤ 50000000000 then 1700 else 2000

def rules25 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "PIT of a household business on revenue",
    -- Law71/2014/QH13 art2(1): "doanh thu từ 100 triệu đồng/năm trở xuống";
    -- art6(1) applies from 1 January 2015. VAT Law48/2024 arts17,18(2) defer
    -- the replacement PIT threshold to 1 January 2026: "Điều 17 ... có hiệu lực
    -- thi hành từ ngày 01 tháng 01 năm 2026". Thus 100m remains for full 2025.
    -- Official held texts: law71 (26 November 2014) SHA25675e761236041639f1ef590962bba5e56b0ce93510a8c00f856ec55095ae7ab0a;
    -- VAT48 (26 November 2024) SHA2568be4caa345b42bce86386831da0bf4a9ed2bebbc54b471535c758431a5277569.
    -- https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2014/11/8160/10628-1-201411731174-712014qh13pdf
    -- https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2024/11/43576/53720-1-20241527-152848-2024-qh15.pdf
    statute := "PIT Law103/VBHN-VPQH (27 August 2025) art10(1)-(3): stated ordinary activity, goods 0.5%, services 2%, production/transport 1.5%, other 1%; Law71/2014/QH13 art2(1) excludes annual revenue 100 million VND or less throughout 2025; VAT Law48/2024 arts17,18(2) defer the replacement PIT threshold to 1 January 2026",
    taxable := fun a _ => let r := vnRevenue a; if r > 100000000 then bp r (vnRate25 a) else 0,
    acts := [.flat "PIT on household business revenue" 10000] },
  { key := "employerHousingValue", who := .adult, name := "Housing provided by the employer",
    statute := "Circular 111/2013/TT-BTC art. 2 (2) (đ) (rent of housing paid by the employer is taxable up to 15 % of total taxable employment income excluding housing)",
    taxable := fun a _ => min (num a "employerHousingValue") (bp (num a "wages") 1500), acts := [.nonContributoryWages] },
  { key := "childInvestmentIncome", who := .child, name := "The child's interest",
    statute := "Law on PIT 04/2007/QH12 art. 4 (7) (interest on deposits at credit institutions is exempt)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own PIT on wages",
    statute := "Law on PIT 04/2007/QH12 art. 2, art. 3 (2)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

/-- 2 Dec 2026: Nghị quyết 43/2026/QH16 art. 1(1) (in force 24 August 2026, tax periods 2026 and 2027): «Giảm 30% số thuế
thu nhập cá nhân phải nộp ... đối với thu nhập từ kinh doanh của cá nhân cư trú có mức doanh thu hằng năm của năm 2026,
năm 2027 không quá 10 tỷ đồng»; Nghị định 398/2026/NĐ-CP art. 2(2): on the whole business PIT «không phân biệt phương
pháp tính thuế». Basis points of the tax left to pay. -/
def vn26Reduced (r : Int) : Int := if r ≤ 10000000000 then 7000 else 10000

def rules26 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "PIT of a household business on revenue above VND 1 billion",
    statute := "PIT Law 109/2025/QH15 art. 7(3); Law 09/2026/QH16 art. 1; Decree 141/2026/NĐ-CP arts. 1(1), 3: from 1 Jan 2026, elected turnover method only above VND 1 billion and up to VND 3 billion; 0.5% goods, 2% services, 1.5% production/transport and attached-goods services, 5% listed digital content, 1% other on the excess revenue",
    taxable := fun a _ => let r := vnRevenue a; if vn26Turnover a then bp (bp (pos (r - 1000000000)) (vnRate26 a)) (vn26Reduced r) else 0,
    acts := [.flat "PIT on household business revenue" 10000] },
  { key := "businessRevenue", who := .adult, name := "PIT of an individual business on net profit",
    statute := "Law on PIT 109/2025/QH15 art. 7 (2); Decree 141/2026/NĐ-CP art. 1 (1) (revenue above VND 1 billion on profit method or above VND 3 billion: 15 % up to VND 3 bn, 17 % to VND 50 bn, 20 % above)",
    taxable := fun a _ => let r := vnRevenue a;
      if r > 1000000000 && !vn26Turnover a && vnHasCosts a then bp (bp (pos (r - num a "businessCosts")) (vn26ProfitRate r)) (vn26Reduced r) else 0,
    acts := [.flat "PIT on business profit" 10000] },
  { key := "employerHousingValue", who := .adult, name := "Housing provided by the employer",
    statute := "Decree 253/2026/NĐ-CP art. 5 (2) (h) (rent of housing paid by the employer is taxable up to 15 % of total taxable employment income excluding housing)",
    taxable := fun a _ => min (num a "employerHousingValue") (bp (num a "wages") 1500), acts := [.nonContributoryWages] },
  { key := "childInvestmentIncome", who := .child, name := "The child's interest",
    statute := "Law on PIT 109/2025/QH15 art. 4 (6) (interest on deposits at credit institutions is exempt)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own PIT on wages",
    statute := "Law on PIT 109/2025/QH15 art. 2, art. 3 (2)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def disp25 : List DispRule := []
def disp26 : List DispRule := []

/-- A business input without its statutory class or required 2026 profit facts is unpriced. -/
def vnInputNotes (y26 : Bool) (g : CanonGlobal) : List String :=
  let adults := arr (hhJ g) "adults"
  let missingClass := adults.any fun a =>
    let r := vnRevenue a
    if y26 then vn26Turnover a && vnRate26 a == 0
    else r > 100000000 && vnRate25 a == 0
  let missingCosts := y26 && adults.any (fun a =>
    vnRevenue a > 1000000000 && !vn26Turnover a && !vnHasCosts a)
  let invalidElection := y26 && adults.any (fun a =>
    vnRevenue a > 3000000000 && flag a "simplifiedRegime")
  let invalidSeparate := adults.any (fun a => has a "vnSeparateSelfEmploymentRevenue" &&
    (vnSeparateRevenue a).isNone)
  (if invalidSeparate then ["1100 incomplete: vnSeparateSelfEmploymentRevenue needs nonnegative integer businessRevenue and additional gross receipts outside that revenue, in the same statutory activity class"] else []) ++
  (if missingClass then ["1100 incomplete: businessRevenue requires a statutory business activity class"] else []) ++
  (if missingCosts then ["1100 incomplete: 2026 business profit needs numeric businessCosts or an explicit eligible turnover-method election"] else []) ++
  (if invalidElection then ["1100 incomplete: 2026 turnover-method election is unavailable above VND 3 billion annual revenue"] else [])

def withInputNotes (y26 : Bool) (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ vnInputNotes y26 g }

def dated (d : DatedModel) : DatedModel :=
  let d' := wrapDated rules25 rules26 disp25 disp26 d
  { base := withInputNotes false (d'.base),
    years := (d'.years).map (fun m => withInputNotes ((m.year.toNat?.getD 2026) >= 2026) m) }

def model (m : GlobalModel) : GlobalModel := withInputNotes false (wrap rules25 disp25 m)

-- Separate selfEmployment > (businessRevenue - businessCosts) in stated activity class (2025 & 2026)
private def testSepA : Json :=
  Json.mkObj [("businessActivity", Json.str "services"), ("businessRevenue", Json.num 270000000),
              ("businessCosts", Json.num 0), ("selfEmployment", Json.num 810000000)]
private def testSepASimp : Json :=
  Json.mkObj [("businessActivity", Json.str "services"), ("businessRevenue", Json.num 270000000),
              ("businessCosts", Json.num 0), ("selfEmployment", Json.num 810000000),
              ("simplifiedRegime", Json.bool true)]
private def testProfitOnlyA : Json :=
  Json.mkObj [("businessActivity", Json.str "services"), ("businessRevenue", Json.num 1000000000),
              ("businessCosts", Json.num 200000000), ("selfEmployment", Json.num 800000000)]
#guard vnRevenue testSepA == 1080000000
#guard vnRevenue testProfitOnlyA == 1000000000
#guard bp (vnRevenue testSepA) (vnRate25 testSepA) == 21600000
#guard bp (pos (vnRevenue testSepA - num testSepA "businessCosts")) (vn26ProfitRate (vnRevenue testSepA)) == 162000000
#guard vn26Turnover testSepASimp && bp (pos (vnRevenue testSepASimp - 1000000000)) (vnRate26 testSepASimp) == 1600000

end VnGlobal.HouseholdConcepts
