import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import ZaGlobal.Cover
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

namespace ZaGlobal.HouseholdConcepts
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
  | add (field : TaxKernel.InputKey) (heads : Heads)
  | deduct
  | flat (name : String) (rateBp : Int)
  | scale (name : String) (bands : List (Int × Int)) (multBp : Int)
  | scaleIncrement (name : String) (bands : List (Int × Int)) (priorKey : String)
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
  contextualTaxable : Option (Json → CanonGlobal → Int) := none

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
  | .scaleIncrement name bands priorKey =>
    let prior := pos (num person priorKey)
    let schedule := Schedule.ofList bands
    let due := (schedule.ticks (prior + pos x) - schedule.ticks prior) / 10000
    if due == 0 then st else { st with out := st.out ++ [flatCharge .pit name due (statute := r.statute) (base := x)] }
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
    let x := match r.contextualTaxable with
      | some taxable => taxable p st.g
      | none => r.taxable p h0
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
  let g1 := if ds1.isEmpty && !g.disposals.isEmpty && g.household.capitalGains != 0 then
    withHh g1 (TaxKernel.K.«capitalGains».setInt (hhJ g1) 0)
    else g1
  let g' := if chr == 0 then g1 else withHh g1 (TaxKernel.K.«charitable».addInt (hhJ g1) chr)
  { g := g', out := st.out ++ delta m args g g' .every (String.intercalate ", " (used.map (·.name)))
      (String.intercalate "; " (used.map (·.statute))) 0 }

/-- Discount or premium accrued on a bond. Income Tax Act 58 of 1962 s. 24J (3), opening words as substituted by
s. 24 (1) (i) of the Revenue Laws Amendment Act 32 of 2004 (sars.gov.za, Amendment Acts; from 1 January 2005): where a person
is the holder of an instrument during a year of assessment there "shall for the purposes of this Act be deemed to have
accrued to that person and must be included in the gross income of that person during that year of assessment
(whether or not that amount constitutes a receipt or accrual of a capital nature), an amount of interest", and Eighth Schedule
para 35 (3) (a) takes amounts included in gross income out of the proceeds of the disposal. A disposal record gives
proceeds and cost only, so the part of the gain that is accrued interest is an input: `disposals[].accruedDiscount`.
That part (at most the gain) is taxed as the household's interest and leaves the proceeds; absent = none. -/
def runAccrued (m : GlobalModel) (args : List String) (st : St) : St :=
  let g := st.g
  let xs := dispOf g
  let amt (d : Json) : Int := min (pos (TaxKernel.K.«accruedDiscount».int d)) (pos (TaxKernel.K.«proceeds».int d - TaxKernel.K.«cost».int d))
  let tot := isum (xs.map amt)
  if g.entity == .company || tot == 0 then st else
  let ys := xs.map fun d => if amt d == 0 then d else TaxKernel.K.«proceeds».addInt d (-(amt d))
  let g1 := { g with disposals := ys.map parseDisposal, raw := g.raw.setObjVal! TaxKernel.K.«disposals».name (Json.arr ys.toArray) }
  let g' := withHh g1 (TaxKernel.K.«interest».addInt (hhJ g1) tot)
  let sta := "Income Tax Act s. 24J (3) (interest accrued on an instrument is gross income whether or not of a capital nature); Eighth Schedule para 35 (3) (a) (proceeds less amounts included in gross income); disposals[].accruedDiscount"
  let cs := delta m args g g' .every "Accrued discount on a bond taxed as interest" sta tot
  { st with g := g', out := st.out ++ cs }

def present (rs : List Rule) (ds : List DispRule) (g : CanonGlobal) : Bool :=
  let h := hhJ g
  rs.any (fun r => (people r h).any (fun (_, p) => has p r.key)) || ds.any (fun r => (dispOf g).any (fun d => has d r.key))
    || (dispOf g).any (fun d => TaxKernel.K.«accruedDiscount».int d > 0)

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
  let st := runDisp m args ds (runAccrued m args { g := g })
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

private def aggregateGain (g : CanonGlobal) : Option Disposal :=
  match (TaxKernel.K.«adults».arr (hhJ g)).toList with
  | [adult] =>
    if g.entity != .company && g.disposals.isEmpty && g.household.capitalGains > 0 &&
        adult.getObjValD TaxKernel.K.«taxResident».name != Json.bool false then
      some { kind := .other, proceeds := g.household.capitalGains, cost := 0 }
    else none
  | _ => none

private def withAggregateGain (stack : Family) : Family :=
  if (stack.id != some TaxKernel.Global.stackFamilyId) then stack else
  { stack with run := fun args g prev =>
      match aggregateGain g with
      | some netGain =>
        (stack.run args { g with disposals := [netGain] } prev).map fun charge =>
          { charge with event := "household capital gains", onDisposal := false } -- Income Tax Act s. 26A; Eighth Schedule paras. 5(1), 10(a)
      | none => stack.run args g prev }

private def unallocatedGainNotes (g : CanonGlobal) : List String :=
  if g.entity != .company && g.disposals.isEmpty && g.household.capitalGains > 0 &&
      ((TaxKernel.K.«adults».arr (hhJ g)).toList).length > 1 then
    ["Incomplete PIT total: household.capitalGains has no owner allocation. Supply disposals with the person index for each beneficial owner's share (Income Tax Act s. 26A; Eighth Schedule paras. 5(1), 10(a))."]
  else []

def wrap (rs : List Rule) (ds : List DispRule) (m : GlobalModel) : GlobalModel :=
  let m := { m with
    families := m.families.map withAggregateGain
    unsupported := fun args g =>
      let notes := m.unsupported args g
      ((unallocatedGainNotes g).filter fun note => !notes.contains note) ++ notes }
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

end ZaGlobal.HouseholdConcepts

namespace ZaGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## South Africa (Income Tax Act 58 of 1962; sars.gov.za, treasury.gov.za) -/

/-- Second Schedule para. 5-6: retirement fund lump sum benefits and severance benefits table. -/
def zaLump : List (Int × Int) := [(0, 0), (550000, 1800), (770000, 2700), (1155000, 3600)]

def zaS11FWageLimit (cap : Int) (adult : Json) : Int :=
  let remuneration := pos (TaxKernel.K.«wages».int adult) + pos (TaxKernel.K.«employerPensionContribution».int adult)
  min cap (min (bp remuneration 2750) remuneration)

private def zaS11FEmployerNet (cap : Int) (cgt : StackRule) (adult : Json) (g : CanonGlobal) : Int :=
  let contribution := pos (TaxKernel.K.«employerPensionContribution».int adult)
  let wageOnly := pos (contribution - zaS11FWageLimit cap adult)
  if adult.getObjValD TaxKernel.K.«taxResident».name == Json.bool false then wageOnly else
  match g.household.adults with
  | [person] =>
    let remuneration := pos person.wages + pos person.pension + contribution
    let ordinary := ZaTax.personTI person g.household.interest g.household.rentalIncome + contribution
    let gainInput := match aggregateGain g with
      | some gain => { g with disposals := [gain] }
      | none => g
    let gain := ((cgt.amounts 1 gainInput).head?.map (·.2)).getD 0
    let limit := min cap (min (bp (max remuneration (ordinary + gain)) 2750) (pos ordinary)) -- Income Tax Act s. 11F(2)(a)–(c)
    pos (contribution - limit)
  | people =>
    -- s. 11F (2) limits the deduction of "a person": each spouse has the limit on his or her own remuneration and
    -- taxable income (spouses are taxed separately, s. 5 (1)); investment income is shared as the 1.x model shares it.
    -- A taxable capital gain is not added here (the line does not say whose it is): the limit is not overstated.
    match (((TaxKernel.K.«adults».arr (hhJ g)).toList).zipIdx.filter (fun (a, _) => a == adult)).head? with
    | some (_, i) =>
      match people[i]? with
      | some person =>
        let sh (x : Int) : Int := if i == 0 then half1 x else half2 x
        let remuneration := pos person.wages + pos person.pension + contribution
        let ordinary := ZaTax.personTI person (sh g.household.interest) (sh g.household.rentalIncome) + contribution
        let limit := min cap (min (bp (max remuneration ordinary) 2750) (pos ordinary)) -- Income Tax Act s. 11F(2)(a)–(c)
        pos (contribution - limit)
      | none => wageOnly
    | none => wageOnly

/-- Income Tax Act s. 18A (1): bona fide donations to approved organisations are deducted from taxable income, "as
does not exceed ten per cent of the taxable income (excluding any retirement fund lump sum benefit, retirement fund
lump sum withdrawal benefit and severance benefit) of the taxpayer as calculated before allowing any deduction under
this section". The household's `charitable` is read as the first adult's donations; the excess carried to the next
year (s. 18A (1) proviso) is not modelled. The taxable capital gain is in taxable income (s. 26A): added for a
one-adult household, where the line says whose it is. -/
private def za18A (cgt : StackRule) (_h : Json) (g : CanonGlobal) : Int :=
  let don := pos (TaxKernel.K.«charitable».int (hhJ g))
  match g.household.adults with
  | [] => 0
  | person :: rest =>
    let sh (x : Int) : Int := if rest.isEmpty then x else half1 x
    let ordinary := ZaTax.personTI person (sh g.household.interest) (sh g.household.rentalIncome)
    let gain := if !rest.isEmpty then 0 else
      let gainInput := match aggregateGain g with
        | some gain => { g with disposals := [gain] }
        | none => g
      ((cgt.amounts 1 gainInput).head?.map (·.2)).getD 0
    min don (bp (pos (ordinary + gain)) 1000)

def zaRules (cap11F : Int) (cgt : StackRule) : List Rule := [
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Tax on a severance benefit (lump sum table)",
    statute := "Income Tax Act s. 1 (1) severance benefit, para. (d) of gross income; Second Schedule paras. 5-6 (0 % to R550,000, 18 % to R770,000, 27 % to R1,155,000, 36 % above)",
    taxable := fun adult _ => if ZaGlobal.Cover.zaSeveranceEligible adult then pos (TaxKernel.K.«terminationPayment».int adult) else 0,
    -- Act 3 of 2026 Schedule I para. 9 (b)-(c): the tax on a retirement fund lump sum benefit or a severance benefit is
    -- the table tax on the aggregate of that benefit and the other such benefits, less the table tax on the others:
    -- one R550 000 band for both. The year's retirement lump sum is the prior amount of the severance benefit.
    acts := [.scaleIncrement "Tax on severance benefit" zaLump "retirementLumpSum"] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Tax on a retirement fund lump sum benefit",
    statute := "Income Tax Act Second Schedule paras. 2, 5; Act 3 of 2026 Schedule I para. 9(b)(i)-(ii): tax the current and qualifying prior taxable benefits together and subtract tax on the prior taxable benefits",
    taxable := fun a _ => TaxKernel.K.«retirementLumpSum».int a,
    acts := [.scaleIncrement "Tax on retirement lump sum" zaLump "zaPriorRetirementLumpSumTaxable"] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Employer retirement fund contributions above the deduction limit",
    statute := "Income Tax Act Seventh Schedule para. 12D and s. 11F(2), (4): employer contributions included as a fringe benefit; deduction limited to R350 000, 27.5 % of the higher of remuneration and taxable income, and taxable income excluding taxable capital gains",
    taxable := fun adult _ => pos (TaxKernel.K.«employerPensionContribution».int adult - zaS11FWageLimit cap11F adult),
    contextualTaxable := some (zaS11FEmployerNet cap11F cgt),
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«zaS11FUnusedWageOnlyContributions», who := .adult, name := "Deduction for prior unused retirement fund contributions",
    statute := "Income Tax Act s. 11F(2)–(4): qualifying unused contributions deemed current, subject to the remaining deduction limits in the full-year wage profile",
    taxable := fun adult _ =>
      let unused := pos (TaxKernel.K.«zaS11FUnusedWageOnlyContributions».int adult)
      let current := pos (TaxKernel.K.«employerPensionContribution».int adult)
      min unused (pos (zaS11FWageLimit cap11F adult - current)),
    acts := [.sub TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Fringe benefit: right of use of a motor vehicle",
    statute := "Income Tax Act Seventh Schedule para. 7 (4) (3.5 % of the determined value for each month; 3.25 % with maintenance plan not applied)",
    taxable := fun adult _ => ZaGlobal.Cover.ordinaryCompanyCarBenefit adult, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Gain on vesting of an equity instrument",
    statute := "Income Tax Act s. 8C (gain on vesting of an equity instrument acquired by virtue of employment is income)",
    taxable := fun a _ => TaxKernel.K.«employeeShareBenefit».int a, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Farming income",
    statute := "Income Tax Act s. 26 and First Schedule (farming operations: taxable income from farming)",
    taxable := fun a _ => TaxKernel.K.«farmIncome».int a, acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Income of a minor child from a parent's donation",
    statute := "Income Tax Act s. 7 (3) (income received by a minor child by reason of a donation, settlement or other disposition by the parent is the parent's income)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then TaxKernel.K.«childInvestmentIncome».int c else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Normal tax of an adult child on investment income",
    statute := "Income Tax Act s. 5 (an adult child is taxed on their own taxable income)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then 0 else TaxKernel.K.«childInvestmentIncome».int c, acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own tax on remuneration",
    statute := "Income Tax Act s. 5 (normal tax on the child's own taxable income)",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«charitable», who := .household, name := "Deduction of donations to approved public benefit organisations",
    statute := "Income Tax Act s. 18A (1): donations deducted up to 10 % of taxable income before the deduction (lump sum and severance benefits excluded)",
    taxable := fun h _ => TaxKernel.K.«charitable».int h,
    contextualTaxable := some (za18A cgt),
    acts := [.deduct] } ]

/-- Income Tax Act s. 11F(2)(a): enacted R350 000 cap; B34-2026 clause 7 is not applied pending enactment. -/
def rules25 : List Rule := zaRules 350000 ZaGlobal.zaCgt
def rules26 : List Rule := zaRules 350000 ZaGlobal.Y2026.zaCgt26

def disp25 : List DispRule := [
  { key := TaxKernel.K.«buyerConnected», name := "Disposal to a connected person",
    statute := "Income Tax Act Eighth Schedule para. 38 (1) (non-arm's length disposal to a connected person: market value), para. 39 (loss on disposal to a connected person ring-fenced)",
    rw := connectedRw 0 true },
  { key := TaxKernel.K.«acquiredBy», name := "Base cost of an asset received by donation, inheritance or from a spouse",
    statute := "Income Tax Act Eighth Schedule para. 38 (1) (donation: market value), s. 9HA (1) and s. 25 (2) (a) (heir: market value at death), s. 9HB (1) (b) (spouse: roll-over at the transferor's base cost)",
    rw := basisRw true true false },
  { key := TaxKernel.K.«donatedToCharity», name := "Donation of an asset to a public benefit organisation",
    statute := "Income Tax Act Eighth Schedule para. 62 (capital gain disregarded), s. 18A (deduction up to 10 % of taxable income)",
    rw := charityRw2 true 2 } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bandTax zaLump 800000 == 47700

end ZaGlobal.HouseholdConcepts

namespace ZaGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m
def outer (d : DatedModel) : DatedModel := outerDated rules25 rules26 disp25 disp26 d

end ZaGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : ZaGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : ZaGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : ZaGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : ZaGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : ZaGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : ZaGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard ZaGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard ZaGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (ZaGlobal.HouseholdConcepts.arr (ZaGlobal.HouseholdConcepts.hhJ (ZaGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (ZaGlobal.HouseholdConcepts.num a "selfEmployment", ZaGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (ZaGlobal.HouseholdConcepts.arr (ZaGlobal.HouseholdConcepts.hhJ (ZaGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (ZaGlobal.HouseholdConcepts.num a "selfEmployment", ZaGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (ZaGlobal.HouseholdConcepts.arr (ZaGlobal.HouseholdConcepts.hhJ (ZaGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (ZaGlobal.HouseholdConcepts.num a "selfEmployment", ZaGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end
