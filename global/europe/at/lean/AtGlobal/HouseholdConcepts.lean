import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import AtTax.Household
import AtGlobal.ShareAward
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

namespace AtGlobal.HouseholdConcepts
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
  itemizeEmployer : Bool := false
  /-- L057 (reviewer D17): the ordinary share-benefit rule (EStG § 3 (1) Z 15 lit. b), which is not bound to the ASVG
  special-payment schedule; a typed flag instead of a read of `name`. -/
  ordinaryShareBenefit : Bool := false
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

private def employerComponent (heading : Oecd) : Bool :=
  heading == .sscEmployer || heading == .payroll -- ASVG § 51; FLAG § 41 and KommStG § 9 are separate employer charges.

private def employerComponentChanges (before after : List Charge) (reason : String) : List Charge :=
  let key := fun (row : Charge) => (row.oecd, row.tax, row.event, row.bearer, row.level, row.statute)
  let employers := fun (rows : List Charge) => rows.filter (fun row => employerComponent row.oecd)
  let oldRows := employers before
  let newRows := employers after
  ((newRows ++ oldRows).eraseDupsBy (fun left right => key left == key right)).filterMap fun row =>
    let matching := fun (rows : List Charge) => rows.filter (fun entry => key entry == key row)
    let oldGroup := matching oldRows
    let newGroup := matching newRows
    let diff := fun (field : Charge → Int) => isum (newGroup.map field) - isum (oldGroup.map field)
    let base := diff (·.base)
    let relieved := diff (·.relieved)
    let gross := diff (·.gross)
    let credit := diff (·.credit)
    if base == 0 && relieved == 0 && gross == 0 && credit == 0 then none else
      some { row with base, relieved, gross, credit, due := gross - credit, statute := row.statute ++ "; " ++ reason }

/-- The charges the model computes on `g'` less those on `g`, heading by heading. -/
def delta (m : GlobalModel) (args : List String) (g g' : CanonGlobal) (hd : Heads) (name statute : String)
    (base : Int) (itemizeEmployer : Bool := false) : List Charge :=
  let a := (chargesOf m args g').filter hd.sel
  let b := (chargesOf m args g).filter hd.sel
  let keys := ((a ++ b).map (fun c => (c.oecd, c.bearer, c.level))).eraseDups
  let grouped := (keys.filter (fun key => !itemizeEmployer || !(employerComponent key.1))).filterMap fun (o, br, lv) =>
    let d := sumOf a o br lv - sumOf b o br lv
    if d == 0 then none else some (flatCharge o name d (level := lv) (bearer := br) (statute := statute) (base := base))
  grouped ++ (if itemizeEmployer then employerComponentChanges b a statute else [])

/-- Deduct `x` from an adult's wages, then self-employment, then pension. -/
def deductFrom (a : Json) (x : Int) : Json :=
  let w := min x (pos (TaxKernel.K.«wages».int a))
  let s := min (x - w) (pos (TaxKernel.K.«selfEmployment».int a))
  let p := min (x - w - s) (pos (TaxKernel.K.«pension».int a))
  addI (addI (TaxKernel.K.«wages».addInt a (-w)) "selfEmployment" (-s)) "pension" (-p)

def adultFields : List String := ["wages", "selfEmployment", "pension", "age", "atFarmPitAmount"]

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
    { st with g := g', out := st.out ++ delta m args g g' hd r.name r.statute x r.itemizeEmployer }
  | .deduct =>
    match r.std with
    | some _ => { st with pool := st.pool ++ [(ai, x, r)] }
    | none =>
      let g' := if r.against == deductDefault then withHh g (mapIdx h "adults" ai (fun a => deductFrom a x))
        else deductOn g ai r.against x
      -- EStG § 16 Abs. 1 Z 1: this interest has already reduced the positive rent in the repriced household.
      let g' := if r.key.name == TaxKernel.K.«investmentLoanInterest».name && r.against == ["rentalIncome"] && TaxKernel.K.«atRentalCurrentLossOffsetConfirmed».bool h then
        withHh g' ((hhJ g').setObjVal! TaxKernel.K.«atRentalCurrentLossOffsetConfirmed».name (.bool false)) else g'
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
  -- GSVG §§ 35a, 35b; ASVG § 45: adding undated shares must not retrospectively qualify the original cash wages.
  let home := hhJ g
  let ineligible := fun adult => TaxKernel.K.«atCombinedSocialCeilingConfirmed».bool adult && TaxKernel.K.«employeeShareBenefit».int adult > 0 &&
    (AtTax.combinedEmploymentBase? g.year (AtTax.parseOpts args).payments home adult (AtTax26.ypOf g.year).hbglMonth).isNone
  let adults := TaxKernel.K.«adults».arr home
  let initial := if adults.any ineligible then withHh g (home.setObjVal! TaxKernel.K.«adults».name (.arr (adults.map fun adult =>
    if ineligible adult then adult.setObjVal! TaxKernel.K.«atCombinedSocialCeilingConfirmed».name (.bool false) else adult))) else g
  let st := runDisp m args ds { g := initial }
  let st := rs.foldl (runRule m args (hhJ g)) st
  let final := if st.pool.isEmpty then st else runPool m args (hhJ g) st
  final.out ++ TerminationAssessment.charges (toString m.year) args g final.g ++ ShareAward.charges (toString m.year) args g

/-- EStG § 67 Abs. 6: explicit confirmation that the entire amount qualifies
for 6% and that no contribution deduction is required. -/
def terminationSixEligible (a : Json) : Bool :=
  TaxKernel.K.«atTerminationSixPercentAllConfirmed».bool a && !(TaxKernel.K.«atTerminationOrdinaryAssessmentConfirmed».bool a)

def terminationYearOk (g : CanonGlobal) : Bool :=
  let rawH := match g.raw.getObjVal? TaxKernel.K.«household».name with | .ok h => h | .error _ => g.raw
  (g.year == 2025 || g.year == 2026) && g.household.year == g.year &&
    (TaxKernel.K.«year».has g.raw || TaxKernel.K.«year».has rawH) &&
    (!(TaxKernel.K.«year».has g.raw) || TaxKernel.K.«year».int g.raw == (g.year : Int)) &&
    (!(TaxKernel.K.«year».has rawH) || TaxKernel.K.«year».int rawH == (g.year : Int))

/-- EStG § 26 Z 7 lit. a; ASVG § 49: a separately identified, fully wage-funded
payment included in the stated total, not a split inferred from an indivisible payment. -/
def pensionSplitValid (adult : Json) : Bool :=
  let portion := TaxKernel.K.«atPensionConvertedWages».int adult
  TaxKernel.K.«atPensionWageConversionTaxable».bool adult && TaxKernel.K.«atPensionConvertedWages».has adult &&
    AtTax.wholeNumberOrAbsent adult "atPensionConvertedWages" &&
    AtTax.wholeNumberOrAbsent adult "employerPensionContribution" &&
    0 < portion && portion ≤ TaxKernel.K.«employerPensionContribution».int adult

def pensionSplitYearOk (g : CanonGlobal) : Bool :=
  let original := g.raw.getObjValD TaxKernel.K.«household».name
  terminationYearOk g && AtTax.wholeNumberOrAbsent g.raw "year" &&
    AtTax.wholeNumberOrAbsent original "year"

def rentalLossRouteOk (g : CanonGlobal) : Bool :=
  g.entity == .household && pensionSplitYearOk g

/-- EStG § 26 Z 7 lit. a; ASVG § 49 Abs. 3 Z 18 lit. b: the entire additional payment
is by the employer to a qualifying domestic Pensionskasse under BPG § 2 Z 1, not from an existing wage entitlement. -/
def additionalPensionEligible (args : List String) (g : CanonGlobal) (adult : Json) : Bool :=
  let household := g.household.raw
  let option := (AtTax.parseOpts args).payments
  let payments := if (household.getObjVal? TaxKernel.K.«atPayments».name).isOk then TaxKernel.K.«atPayments».int household else option.getD 0
  g.entity == .household && pensionSplitYearOk g && AtTax.additionalPensionFacts adult &&
    AtTax.wholeNumberOrAbsent household "atPayments" && 12 ≤ payments && payments ≤ 14 &&
    option.getD payments == payments

/-- ASVG §§ 49 Abs. 2, 54; EStG § 3 Abs. 1 Z 15 lit. b: one confirmed
special share benefit, unused annual ceilings and exemption, full contribution
rates, twelve regular payments, and one Vienna workplace. -/
def shareSpecialCap (h : Json) : Int := if TaxKernel.K.«year».int h == 2026 then 13860 else 12900

def shareSpecialEligible (a h : Json) : Bool :=
  let y := TaxKernel.K.«year».int h
  let age := TaxKernel.K.«age».int a
  let pay := TaxKernel.K.«wages».int a
  TaxKernel.K.«atShareSpecialConfirmed».bool a && TaxKernel.K.«atShareSpecialFullRatesConfirmed».bool a &&
    TaxKernel.K.«atShareSpecialViennaConfirmed».bool a && TaxKernel.K.«employeeShareScheme».bool a &&
    (y == 2025 || y == 2026 || (y == 0 && !(TaxKernel.K.«year».has h))) && TaxKernel.K.«atPayments».int h == 12 &&
    AtTax.wholeNumberOrAbsent h "year" && AtTax.wholeNumberOrAbsent h "atPayments" &&
    ["age", "wages", "employeeShareBenefit"].all (AtTax.wholeNumberOrAbsent a) &&
    0 < age && age < 60 && pay > 17520 && pos (TaxKernel.K.«employeeShareBenefit».int a - 3000) >= shareSpecialCap h &&
    ["terminationPayment", "employerPensionContribution", "companyCarListPrice", "employerHousingValue",
      "wagesForWorkAbroad", "socialContributionAssessmentBase", "selfEmployment", "farmIncome", "pension"].all
        (fun k => num a k == 0) && !(TaxKernel.K.«inboundRegimeElected».bool a) && !(TaxKernel.K.«atPensionDeferralFullYear».bool a)

/-- ASVG §§ 45, 54: the separately capped award assumes no other special payment. -/
def shareSpecialSchedule (args : List String) (g : CanonGlobal) : Bool :=
  terminationYearOk g && ((AtTax.parseOpts args).payments.getD 12 == 12)

def familyName : String := "household concepts (optional inputs)"

def family (m : GlobalModel) (rs : List Rule) (ds : List DispRule) : Family :=
  { name := familyName, covers := [],
    run := fun args g _ => if g.entity == .company || !present rs ds g then [] else
      let terms := rs.filter fun r => (r.key.name != TaxKernel.K.«terminationPayment».name || terminationYearOk g) &&
        (r.key.name != TaxKernel.K.«atPensionConvertedWages».name || pensionSplitYearOk g) &&
        (r.key.name != TaxKernel.K.«employeeShareBenefit».name || r.ordinaryShareBenefit || shareSpecialSchedule args g)
      runAll m terms ds args g }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A line without the concept keys: the family books nothing. -/
theorem family_none (m : GlobalModel) (rs : List Rule) (ds : List DispRule) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : present rs ds g = false) : (family m rs ds).run args g prev = [] := by
  simp [family, h]

def wrap (rs : List Rule) (ds : List DispRule) (m : GlobalModel) : GlobalModel :=
  if rs.isEmpty && ds.isEmpty then m else { m with
    families := m.families ++ [family m rs ds],
    unsupported := fun args g => m.unsupported args g ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«terminationPayment».int a > 0 &&
          !(terminationYearOk g && terminationSixEligible a) && (TerminationAssessment.amount (toString m.year) args g a).isNone) then
        ["EStG § 67; ASVG § 49 Abs. 3 Z 7: termination-payment classification, assessment or payment-month facts outside the confirmed scopes are not computed"] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«atShareSpecialConfirmed».bool a && TaxKernel.K.«employeeShareBenefit».int a > 0) then
        ShareAward.notice (toString m.year) args g else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«atShareSpecialConfirmed».bool a && TaxKernel.K.«employeeShareBenefit».int a > 0 &&
          !(shareSpecialSchedule args g && shareSpecialEligible a (hhJ g))) then
        ["ASVG §§ 49, 54; FLAG § 41; KommStG § 9: special share benefit outside the confirmed contribution scope is not computed"] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«farmIncome».int a != 0 &&
          !(pensionSplitYearOk g && (AtTax.farmOverlapUv? g.year (AtTax.parseOpts args).payments (hhJ g) a
            (AtTax26.ypOf g.year).hbglMonth).isSome)) then
        ["farmIncome: BSVG insurance, contributions and their deductibility depend on agricultural facts and are not computed"] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«atPensionWageConversionTaxable».bool a && TaxKernel.K.«employerPensionContribution».int a > 0) then
        ["Pension wage conversion: equal payment timing is assumed; deductibility of employee contributions is not computed; the employerPensionContribution input is not added to gross or net"] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => (a.getObjVal? TaxKernel.K.«atPensionConvertedWages».name).isOk &&
          !(pensionSplitYearOk g && pensionSplitValid a)) then
        ["EStG § 26 Z 7 lit. a: stated converted wage amount, confirmation or year is invalid; no pension wage conversion is assessed"] else []) ++
      (if pensionSplitYearOk g && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => pensionSplitValid a &&
          TaxKernel.K.«atPensionConvertedWages».int a < TaxKernel.K.«employerPensionContribution».int a) then
        ["EStG § 26 Z 7 lit. a: only the separately identified wage-funded payment is assessed; the remaining pension contribution is not classified or assessed"] else []) ++
      -- EStG § 26 Z 7 lit. a: an explicit opt-out is not added to wages.
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => !(TaxKernel.K.«atPensionWageConversionTaxable».bool a) && TaxKernel.K.«employerPensionContribution».int a > 0 &&
          a.getObjValD TaxKernel.K.«atPensionAdditionalDomesticFundConfirmed».name != Json.bool true &&
          a.getObjValD TaxKernel.K.«atPensionWageConversionTaxable».name == Json.bool false) then
        ["EStG § 26 Z 7 lit. a: employer pension contribution classification is not provided; tax and contributions on any converted wages are not computed"] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«atPensionAdditionalDomesticFundConfirmed».bool a &&
          !(additionalPensionEligible args g a)) then
        ["EStG § 26 Z 7 lit. a; ASVG § 49 Abs. 3 Z 18 lit. b: additional domestic pension fund payment outside the confirmed ordinary wage and payment scope"] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).length >= 2 && TaxKernel.K.«rentalIncome».int (hhJ g) != 0 &&
          !(AtTax.rentalSoleRecipientValid (hhJ g) || AtTax.rentalEqualSharesValid (hhJ g)) then
        [if g.year == 2025 || g.year == 2026 then
          "EStG §§ 2, 28; ABGB § 1237: household rental income is allocated to the first adult; set atRentalEqualSharesConfirmed for equal co-ownership (ABGB § 839) or atRentalSoleRecipientConfirmed with atRentalRecipient"
        else
          "EStG §§ 2, 28; ABGB § 1237: rental income is allocated equally between the first two adults; individual entitlement is not confirmed"] else []) ++
      (if TaxKernel.K.«atRentalLoanInterestConfirmed».bool (hhJ g) && pos (TaxKernel.K.«investmentLoanInterest».int (hhJ g)) > pos (TaxKernel.K.«rentalIncome».int (hhJ g)) &&
          !(rentalLossRouteOk g && AtTax.rentalLossInterest g.year (hhJ g) > 0) then
        ["Rental borrowing interest exceeding rental income: expense and resulting loss are not computed"] else []) }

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

end AtGlobal.HouseholdConcepts

namespace AtGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Austria (EStG 1988, ASVG, Sachbezugswerteverordnung; ris.bka.gv.at) -/

/-- Sachbezugswerteverordnung § 4 (1) Z 2 lit. a: "Der CO2-Emissionswert von 141 Gramm pro Kilometer gilt im
Kalenderjahr 2020 ... und verringert sich beginnend ab dem Kalenderjahr 2021 bis zum Kalenderjahr 2025 um jährlich
3 Gramm" (so 126 g/km from 2025; the limit of the year of first registration applies). -/
def atCo2Base : Int := 141
/-- Sachbezugswerteverordnung § 4 (1) Z 2 lit. a: yearly reduction "um jährlich 3 Gramm" (2021 to 2025). -/
def atCo2Step : Int := 3
/-- Sachbezugswerteverordnung § 4 (1) Z 1: "ein Sachbezug von 2% der tatsächlichen Anschaffungskosten ...
maximal 960 Euro monatlich" (rate in basis points, cap in euros). -/
def atCarPctHigh : Int := 200
def atCarCapHigh : Int := 960
/-- Sachbezugswerteverordnung § 4 (1) Z 2: "ein Sachbezug von 1,5% der tatsächlichen Anschaffungskosten ...
maximal 720 Euro monatlich". -/
def atCarPctLow : Int := 150
def atCarCapLow : Int := 720
/-- Sachbezugswerteverordnung § 4 (2): half value when the monthly distance "im Jahr nachweislich nicht mehr als
500 km" (modelled as at most 12 x 500 km private kilometres a year). -/
def atCarHalfKmMonth : Int := 500

/-- Sachbezugswerteverordnung § 4: 2 % of the acquisition cost a month (at most 960 EUR), 1.5 % (at most 720 EUR) up to
the CO2 limit of the year of first registration (141 g/km in 2020, 3 g/km less each year to 126 g/km in 2025), nil
for cars without CO2 emissions. -/
def atCo2Lim (a : Json) : Int :=
  if !TaxKernel.K.«carAcquiredDate».has a then atCo2Base - 5 * atCo2Step else
  match ((TaxKernel.K.«carAcquiredDate».str a).splitOn "-").head? >>= (·.toInt?) with
  | some y0 => atCo2Base - atCo2Step * (min 2025 (max 2020 y0) - 2020)
  | none => atCo2Base - 5 * atCo2Step

def atCar (a : Json) : Int :=
  let p := TaxKernel.K.«companyCarListPrice».int a
  let fuel := TaxKernel.K.«carFuelType».str a
  if fuel == "electric" || fuel == "hydrogen" || (TaxKernel.K.«carCo2».has a && TaxKernel.K.«carCo2».int a == 0) then 0
  else
    let half := TaxKernel.K.«carPrivateKm».has a && TaxKernel.K.«carPrivateKm».int a ≤ 12 * atCarHalfKmMonth
    let lowCo2 := TaxKernel.K.«carCo2».has a && TaxKernel.K.«carCo2».int a ≤ atCo2Lim a
    let mVal :=
      if lowCo2 then (if half then min (atCarCapLow / 2) (bp p (atCarPctLow / 2)) else min atCarCapLow (bp p atCarPctLow))
      else (if half then min (atCarCapHigh / 2) (bp p (atCarPctHigh / 2)) else min atCarCapHigh (bp p atCarPctHigh))
    12 * mVal

def atRules (hbgl : Int) : List Rule := [
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Einkünfte aus Land- und Forstwirtschaft",
    statute := "EStG 1988 § 21 (Einkünfte aus Land- und Forstwirtschaft), § 17 (Pauschalierung nach der LuF-PauschVO, nicht angewendet)",
    -- EStG § 21 and BSVG § 2: use the farm PIT base without estimating GSVG contributions.
    taxable := fun a _ => TaxKernel.K.«farmIncome».int a, acts := [.add TaxKernel.K.«atFarmPitAmount» .pit] },
  { key := TaxKernel.K.«investmentLoanInterest», who := .household, name := "Schuldzinsen bei Einkünften aus Kapitalvermögen",
    statute := "EStG 1988 § 20 (2) (Aufwendungen in Zusammenhang mit Kapitaleinkünften zum Sondersteuersatz nicht abzugsfähig)",
    taxable := fun h _ => TaxKernel.K.«investmentLoanInterest».int h, acts := [] },
  { key := TaxKernel.K.«investmentLoanInterest», who := .household, name := "Schuldzinsen bei Vermietung und Verpachtung",
    statute := "EStG 1988 § 16 Abs. 1 Z 1 (gezahlte Schuldzinsen im wirtschaftlichen Zusammenhang mit Vermietung und Verpachtung)",
    -- Attests current-year payment, the rental link, and that the expense is not already deducted.
    taxable := fun h _ =>
      if TaxKernel.K.«atRentalLoanInterestConfirmed».bool h && pos (TaxKernel.K.«investmentLoanInterest».int h) ≤ pos (TaxKernel.K.«rentalIncome».int h)
      then pos (TaxKernel.K.«investmentLoanInterest».int h) else 0,
    acts := [.deduct], against := ["rentalIncome"] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Freiwillige Abfertigung: bestätigter 6%-Betrag",
    statute := "EStG 1988 § 67 Abs. 6, 11, 12; ASVG § 49 Abs. 3 Z 7",
    -- The caller confirms that the entire payment qualifies and needs no contribution deduction.
    taxable := fun a _ => if terminationSixEligible a then pos (TaxKernel.K.«terminationPayment».int a) else 0,
    acts := [.flat "Lohnsteuer 6 % (§ 67 (6))" 600] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Beiträge an Pensionskassen aus Arbeitslohn",
    itemizeEmployer := true, -- ASVG § 51 Abs. 3: distinguish each employer contribution on the restored wage.
    statute := "EStG 1988 § 26 Z 7 lit. a (bereits zustehender Arbeitslohn ohne Ausnahme nach § 68 Abs. 5 Z 1 bis 6); ASVG § 49 Abs. 1 und Abs. 3 Z 18",
    -- EStG § 26 Z 7 lit. a; ASVG § 49 Abs. 1, Abs. 3 Z 18 lit. b: contributions in lieu of wages
    -- without a § 68 Abs. 5 Z 1-6 provision remain taxable/insurable wages unless confirmed as an
    -- additional qualifying domestic fund contribution (atPensionAdditionalDomesticFundConfirmed).
    taxable := fun a _ =>
      if !(a.getObjVal? TaxKernel.K.«atPensionConvertedWages».name).isOk &&
          (TaxKernel.K.«atPensionWageConversionTaxable».bool a ||
            (a.getObjValD TaxKernel.K.«atPensionWageConversionTaxable».name != Json.bool false &&
              a.getObjValD TaxKernel.K.«atPensionAdditionalDomesticFundConfirmed».name != Json.bool true))
      then pos (TaxKernel.K.«employerPensionContribution».int a) else 0,
    acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«atPensionConvertedWages», who := .adult, name := "Gesondert bezifferter Arbeitslohn für Pensionskassenbeiträge",
    itemizeEmployer := true,
    statute := "EStG 1988 § 26 Z 7 lit. a; ASVG § 49 Abs. 1 und Abs. 3 Z 18 lit. b",
    taxable := fun a _ => if pensionSplitValid a then TaxKernel.K.«atPensionConvertedWages».int a else 0,
    acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Sachbezug Dienstwagen",
    statute := "EStG 1988 § 15 (2); Sachbezugswerteverordnung § 4 (1)-(1a) (2 % der Anschaffungskosten monatlich, höchstens 960 EUR; 1,5 % bis 126 g/km, höchstens 720 EUR; 0 für Fahrzeuge ohne CO2-Emission); ASVG § 49",
    taxable := fun a _ => atCar a, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Mitarbeiterbeteiligung über dem Freibetrag", ordinaryShareBenefit := true,
    statute := "EStG 1988 § 3 (1) Z 15 lit. b (unentgeltliche oder verbilligte Abgabe von Beteiligungen an alle Arbeitnehmer: 3.000 EUR jährlich steuerfrei), § 15 (2) Z 1; ASVG § 49 (1), (3) Z 18 lit. c; FLAG 1967 § 41 (4) lit. c; KommStG 1993 § 5 (2) lit. c",
    taxable := fun a _ => let x := TaxKernel.K.«employeeShareBenefit».int a; if TaxKernel.K.«atShareSpecialConfirmed».bool a then 0 else if TaxKernel.K.«employeeShareScheme».bool a then pos (x - 3000) else x,
    acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Bestätigte Sonderzahlung aus Mitarbeiterbeteiligung: Arbeitnehmerbeiträge",
    statute := "ASVG §§ 49 Abs. 2 und Abs. 3 Z 18 lit. c, 51 Abs. 3, 54; AMPFG § 2 Abs. 2, 3; EStG § 3 Abs. 1 Z 15 lit. b",
    taxable := fun a h => if shareSpecialEligible a h then shareSpecialCap h else 0,
    acts := [.levy .sscEmployee .entity .social "SV Sonderzahlung Arbeitnehmer" 1707] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Bestätigte Sonderzahlung aus Mitarbeiterbeteiligung: Arbeitgeberbeiträge",
    statute := "ASVG §§ 49 Abs. 2 und Abs. 3 Z 18 lit. c, 51, 54; AMPFG § 2 Abs. 2, 3; IESG § 12; EStG § 3 Abs. 1 Z 15 lit. b",
    taxable := fun a h => if shareSpecialEligible a h then shareSpecialCap h else 0,
    acts := [.levy .sscEmployer .employer .social "SV Sonderzahlung Arbeitgeber" 2048] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Bestätigte Sonderzahlung aus Mitarbeiterbeteiligung: Lohnsummenabgaben",
    statute := "FLAG § 41 Abs. 3, 4 lit. c, 5; KommStG §§ 5 Abs. 2 lit. c, 9; EStG § 3 Abs. 1 Z 15 lit. b",
    taxable := fun a h => if shareSpecialEligible a h then pos (TaxKernel.K.«employeeShareBenefit».int a - 3000) else 0,
    acts := [.levy .payroll .employer .social "DB und Kommunalsteuer Sonderzahlung" 670] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Kapitalertragsteuer des Kindes",
    statute := "EStG 1988 § 1 (jede natürliche Person ist steuerpflichtig), § 27a (27,5 %, 25 % für Geldeinlagen)",
    taxable := fun c _ => TaxKernel.K.«childInvestmentIncome».int c, acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Lohnsteuer und Beiträge des Kindes",
    statute := "EStG 1988 §§ 1, 25; ASVG § 49",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Sachbezug Dienstwohnung",
    statute := "EStG 1988 § 15 (2); Sachbezugswerteverordnung § 2; ASVG § 49 (geldwerter Vorteil aus der Überlassung von Wohnraum)",
    taxable := fun a _ => pos (TaxKernel.K.«employerHousingValue».int a), acts := [.add TaxKernel.K.«wages» .income] },
  -- EStG 1988 § 108g (RIS, version in force since 20.07.2024). Abs. 1: for contributions to a Zukunftsvorsorgeeinrichtung
  -- income tax is refunded "mit einem Pauschalbetrag, der sich nach einem Prozentsatz der im jeweiligen Kalenderjahr
  -- geleisteten Prämie bemisst. Der Prozentsatz beträgt 2,75% zuzüglich des nach § 108 Abs. 1 ermittelten
  -- Prozentsatzes"; § 108 Abs. 1 Z 2: that percentage "darf nicht weniger als 1,5 und nicht mehr als 4 betragen".
  -- Abs. 2: only "für Leistungen im Ausmaß von 1,53% des Sechsunddreißigfachen der Höchstbeitragsgrundlage zur
  -- Sozialversicherung (§ 45 Abs. 1 ASVG) für einen Kalendermonat". Input: `adults[].atZukunftsvorsorgeContributions`
  -- (euros paid in the year). The § 108 percentage follows the bond yield of the year before and is published each
  -- year; its floor of 1,5 is used (4,25 % in all), unless the adult states `atBausparPraemieBp` (150 to 400).
  -- The conditions of Abs. 1 Z 1-3 (no statutory old-age pension, ten-year waiver) are taken as met.
  { key := TaxKernel.K.«atZukunftsvorsorgeContributions», who := .adult, name := "Prämienbegünstigte Zukunftsvorsorge: Erstattung (Prämie)",
    statute := "EStG 1988 § 108g Abs. 1-2, § 108 Abs. 1: 2,75 % plus the building-savings percentage (1,5 to 4 %; floor used) of the year's contributions, up to 1,53 % of 36 times the monthly Höchstbeitragsgrundlage",
    taxable := fun a _ =>
      let room := 153 * 36 * hbgl / 10000
      let pct := if TaxKernel.K.«atBausparPraemieBp».int a ≥ 150 && TaxKernel.K.«atBausparPraemieBp».int a ≤ 400 then TaxKernel.K.«atBausparPraemieBp».int a else 150
      (min (pos (TaxKernel.K.«atZukunftsvorsorgeContributions».int a)) room) * (275 + pct) / 425,
    acts := [.credit "Prämienbegünstigte Zukunftsvorsorge: Erstattung (Prämie)" 425 (-1) true] } ]

def rules25 : List Rule := atRules 6450
def rules26 : List Rule := atRules 6930

-- provenance: property (the typed flag marks exactly the rule the former name test selected)
#guard (rules25.filter (·.ordinaryShareBenefit)).map (·.name) == ["Mitarbeiterbeteiligung über dem Freibetrag"]
#guard (rules26.filter (·.ordinaryShareBenefit)).map (·.name) == ["Mitarbeiterbeteiligung über dem Freibetrag"]
#guard rules25.all (fun r => r.ordinaryShareBenefit == (r.name == "Mitarbeiterbeteiligung über dem Freibetrag"))

def disp25 : List DispRule := [
  { key := TaxKernel.K.«acquiredBy», name := "Anschaffungskosten bei unentgeltlichem Erwerb",
    statute := "EStG 1988 § 27a (4) Z 1 (Kapitalvermögen) und § 30 (1) S. 3, (3) (Grundstücke): bei unentgeltlichem Erwerb die Anschaffungskosten des Rechtsvorgängers",
    rw := basisRw false false false },
  { key := TaxKernel.K.«donatedToCharity», name := "Sachzuwendung an eine begünstigte Einrichtung",
    statute := "EStG 1988 § 18 (1) Z 7 (nur Geldzuwendungen aus dem Privatvermögen absetzbar); die Schenkung ist keine Veräußerung (§ 27 (3), § 30 (1))",
    rw := charityRw2 true 0 } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (40000 : Int)), ("carCo2", toJson (150 : Int))]) == 9600
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (40000 : Int)), ("carFuelType", Json.str "electric")]) == 0
-- provenance: statute (Sachbezugswerteverordnung § 4 (1) Z 2 lit. a: 141 g/km in 2020, minus 3 g a year to 2025)
-- 2020 -> 141; 2023 -> 141 - 3*3 = 132; 2031 -> 141 - 3*5 = 126; no date -> 126
#guard atCo2Lim (Json.mkObj [("carAcquiredDate", Json.str "2019-03-02")]) == 141
#guard atCo2Lim (Json.mkObj [("carAcquiredDate", Json.str "2023-07-14")]) == 132
#guard atCo2Lim (Json.mkObj [("carAcquiredDate", Json.str "2031-01-09")]) == 126
#guard atCo2Lim (Json.mkObj []) == 126
-- provenance: statute (Sachbezugswerteverordnung § 4 (1) Z 1, Z 2, (2); amounts in whole euros, cut down)
-- list price 37 345, CO2 150 g (> 126): 2 % = 746,90 -> 746 a month (cap 960 not reached), 12 x 746 = 8 952
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (37345 : Int)), ("carCo2", toJson (150 : Int))]) == 8952
-- list price 61 337, CO2 150: 2 % = 1 226,74 > 960 cap -> 12 x 960 = 11 520
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (61337 : Int)), ("carCo2", toJson (150 : Int))]) == 11520
-- list price 37 345, CO2 130, first registered 2022 (limit 141 - 2*3 = 135): 1,5 % = 560,175 -> 560, 12 x 560 = 6 720
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (37345 : Int)), ("carCo2", toJson (130 : Int)), ("carAcquiredDate", Json.str "2022-04-01")]) == 6720
-- same car first registered 2024 (limit 129 < 130): 2 % -> 746, 12 x 746 = 8 952
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (37345 : Int)), ("carCo2", toJson (130 : Int)), ("carAcquiredDate", Json.str "2024-04-01")]) == 8952
-- list price 61 337, CO2 120: 1,5 % = 920,055 > 720 cap -> 12 x 720 = 8 640
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (61337 : Int)), ("carCo2", toJson (120 : Int))]) == 8640
-- § 4 (2) half value: 5 999 km a year (<= 12 x 500): CO2 150, 1 % of 37 345 = 373,45 -> 373, 12 x 373 = 4 476
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (37345 : Int)), ("carCo2", toJson (150 : Int)), ("carPrivateKm", toJson (5999 : Int))]) == 4476
-- 6 001 km a year (> 6 000): full 2 % -> 8 952
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (37345 : Int)), ("carCo2", toJson (150 : Int)), ("carPrivateKm", toJson (6001 : Int))]) == 8952
-- half caps: list price 104 711, CO2 150, 3 000 km: 1 % = 1 047,11 > 480 -> 12 x 480 = 5 760; CO2 110: 0,75 % = 785,33 > 360 -> 12 x 360 = 4 320
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (104711 : Int)), ("carCo2", toJson (150 : Int)), ("carPrivateKm", toJson (3000 : Int))]) == 5760
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (104711 : Int)), ("carCo2", toJson (110 : Int)), ("carPrivateKm", toJson (3000 : Int))]) == 4320

end AtGlobal.HouseholdConcepts

namespace AtGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m
def outer (d : DatedModel) : DatedModel := outerDated rules25 rules26 disp25 disp26 d

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- L005 witness: the hypothesis `present rs ds g = false` of `family_none` holds for the rules `rules25` and
`disp25` and a household line without the concept keys, so `family_none` is not vacuous. -/
example : present rules25 disp25 { id := "w", household := { id := "w" } } = false := by decide

end AtGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : AtGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : AtGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : AtGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : AtGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : AtGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : AtGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard AtGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard AtGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (AtGlobal.HouseholdConcepts.arr (AtGlobal.HouseholdConcepts.hhJ (AtGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (AtGlobal.HouseholdConcepts.num a "selfEmployment", AtGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (AtGlobal.HouseholdConcepts.arr (AtGlobal.HouseholdConcepts.hhJ (AtGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (AtGlobal.HouseholdConcepts.num a "selfEmployment", AtGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (AtGlobal.HouseholdConcepts.arr (AtGlobal.HouseholdConcepts.hhJ (AtGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (AtGlobal.HouseholdConcepts.num a "selfEmployment", AtGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end
