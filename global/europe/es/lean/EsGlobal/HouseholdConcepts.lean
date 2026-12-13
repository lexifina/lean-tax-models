import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import ESTax.Household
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

namespace EsGlobal.HouseholdConcepts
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
  | wagesCents
  | pensionPayroll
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
def deltaWhere (m : GlobalModel) (args : List String) (g g' : CanonGlobal) (select : Charge → Bool) (name statute : String)
    (base : Int) : List Charge :=
  let a := (chargesOf m args g').filter select
  let b := (chargesOf m args g).filter select
  let keys := ((a ++ b).map (fun c => (c.oecd, c.bearer, c.level))).eraseDups
  keys.flatMap fun (o, br, lv) =>
    let sb := sumOf b o br lv
    let d := sumOf a o br lv - sb
    if d == 0 then []
    else if sb == 0 && (o == .sscEmployer || o == .sscEmployee) then
      a.filter (fun c => c.oecd == o && c.bearer == br && c.level == lv)
    else [flatCharge o name d (level := lv) (bearer := br) (statute := statute) (base := base)]

def delta (m : GlobalModel) (args : List String) (g g' : CanonGlobal) (hd : Heads) (name statute : String)
    (base : Int) : List Charge :=
  deltaWhere m args g g' hd.sel name statute base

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
  sscBase : CanonGlobal -- LGSS art. 147.1 and 147.2: the contribution base is independent of IRPF exemptions.
  out : List Charge := []
  /-- deductions claimed instead of a standard deduction: (adult index, amount, rule), deducted together at the end -/
  pool : List (Nat × Int × Rule) := []

def rewriteIncome (m : GlobalModel) (args : List String) (r : Rule) (amount : Int) (st : St)
    (hd : Heads) (rewrite : CanonGlobal → CanonGlobal) (skipEmpSsc : Bool := false) : St :=
  let incomeBase := if hd == .ssc then st.g else rewrite st.g
  let contributionBase := if hd == .pit then st.sscBase else rewrite st.sscBase
  let income := if hd == .ssc then [] else
    deltaWhere m args st.g incomeBase (fun tax => hd.sel tax && !Heads.ssc.sel tax) r.name r.statute amount
  let contributions := if hd == .pit then []
    else if skipEmpSsc then
      deltaWhere m args st.sscBase contributionBase (fun tax => Heads.ssc.sel tax && tax.oecd != .sscEmployee) r.name r.statute amount
    else
      delta m args st.sscBase contributionBase .ssc r.name r.statute amount
  { st with g := incomeBase, sscBase := contributionBase, out := st.out ++ income ++ contributions }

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
  keys.flatMap fun (o, br, lv) =>
    let sb := sumOf b o br lv
    let d := sumOf a o br lv - sb
    if d == 0 then []
    else if sb == 0 && (o == .sscEmployer || o == .sscEmployee) then
      a.filter (fun c => c.oecd == o && c.bearer == br && c.level == lv)
    else [flatCharge o name d (level := lv) (bearer := br) (statute := statute) (base := base)]

def runAct (m : GlobalModel) (args : List String) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :=
  let g := st.g
  let h := hhJ g
  let ai := if r.who == .adult then i else 0
  match a with
  | .add field hd =>
    let adult := if r.who == .child && adultFields.contains field then 0 else ai
    let skipEmpSsc := r.key.name == TaxKernel.K.«esFullYearFullTime».name && (ESTax.cashPayShortfallCents? st.g.year person).getD 0 > 0
    rewriteIncome m args r x st hd (fun basis => withHh basis (addTo (hhJ basis) adult field x)) skipEmpSsc
  | .pensionPayroll =>
    rewriteIncome m args r x st .ssc fun basis => withHh basis (mapIdx (hhJ basis) "adults" ai fun adult =>
      let gross := ESTax.centsField adult "wages" + ESTax.centsField adult r.key
      (adult.setObjVal! r.key (toJson 0)).setObjVal! TaxKernel.K.«wages».name (.num ⟨gross, 2⟩)) -- LGSS art. 147.1: the same remuneration enters the contribution base once.
  | .wagesCents =>
    let skipEmpSsc := (ESTax.cashPayShortfallCents? st.g.year person).getD 0 > 0
    rewriteIncome m args r (divR .halfUp x 100) st .income (fun basis => withHh basis (mapIdx (hhJ basis) "adults" ai fun adult =>
      adult.setObjVal! TaxKernel.K.«wages».name (.num ⟨ESTax.centsField adult "wages" + x, 2⟩))) skipEmpSsc -- LIRPF art. 43.1.1.º(b): retain the assessed private-use value in the recipient's pay.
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
    rewriteIncome m args r x st hd (fun basis =>
      withHh basis (mapIdx (hhJ basis) "adults" ai (fun adult => addI adult field (-(min x (pos (num adult field)))))))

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
  let name := String.intercalate ", " (used.map (·.name))
  let statute := String.intercalate "; " (used.map (·.statute))
  { st with g := g', sscBase := g', out := st.out ++ delta m args g g' .every name statute 0 }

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
  let st := runDisp m args ds { g := g, sscBase := g }
  let facts := (hhJ g).setObjVal! TaxKernel.K.«year».name (toJson g.year)
  let st := rs.foldl (runRule m args facts) st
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

end EsGlobal.HouseholdConcepts

namespace EsGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Spain (Ley 35/2006 del IRPF; boe.es) -/

/-- LGSS art. 147.1 and .2(c): assess contractual pay; subtract only an established mandatory amount. -/
def dismissalSscExcess? (year : Nat) (adult : Json) : Option Int := do
  let annual := year == 2025 || year == 2026
  let exemptAmount ← match adult.getObjVal? TaxKernel.K.«esDismissalSscExemptAmount».name with
    | .ok value => value.getInt?.toOption
    | .error _ => if annual then some 0 else none
  let payment := TaxKernel.K.«terminationPayment».int adult
  guard (0 ≤ exemptAmount && exemptAmount ≤ payment)
  if exemptAmount == payment then return 0
  let compatible ← match adult.getObjVal? TaxKernel.K.«esDismissalSscAnnualWageReplay».name with
    | .ok value => value.getBool?.toOption
    | .error _ => some annual
  guard compatible
  return payment - exemptAmount

private def ordinaryDismissalPitExcess? (adult : Json) : Option Int := do
  guard ((adult.getObjValAs? Bool "taxResident").toOption == some true && ESTax.ordinaryPlanTaxpayer adult)
  guard (TaxKernel.K.«esDismissalCourtConfirmedUnfair».bool adult && TaxKernel.K.«esDismissalEffectiveSeparationConfirmed».bool adult)
  let payment ← (adult.getObjValAs? Int "terminationPayment").toOption
  let compulsory ← (adult.getObjValAs? Int "esDismissalSscExemptAmount").toOption
  guard (0 ≤ compulsory && compulsory ≤ payment)
  return payment - min compulsory 180000 -- LIRPF art. 7(e): «en la cuantía establecida con carácter obligatorio», «límite la cantidad de 180.000 euros»; RIRPF art. 1: «real efectiva desvinculación».

private def annualCashMinimum? : Nat → Option Int
  | 2025 => some 16576 -- RD 87/2025 arts. 1, 3.1: «únicamente la retribución en dinero»; «16 576 euros».
  | 2026 => some 17094 -- RD 126/2026 arts. 1, 3.1: «únicamente la retribución en dinero»; «17 094 euros».
  | _ => none

/-- Complete annual cash pay under the applicable contract or collective agreement, before the SMI;
`wages` is actual cash paid for the same ordinary full-time job, with uniform monthly settlements. -/
private def cashPayShortfall? (year : Nat) (adult : Json) : Option Int := do
  let minimum ← annualCashMinimum? year
  let car := ESTax.centsField adult "companyCarListPrice" > 0
  let paid ← match adult.getObjVal? TaxKernel.K.«wages».name with
    | .ok value => value.getInt?.toOption
    | .error _ => if car then some 0 else none
  let agreed ← match adult.getObjVal? TaxKernel.K.«esOrdinaryContractAnnualCashPay».name with
    | .ok value => value.getInt?.toOption
    | .error _ => if paid > 0 && (adult.getObjValAs? Nat "hoursPerWeek").toOption == some 40 then some minimum else none -- ET art. 26.1; LGSS art. 147.1; RD 87/2025 and RD 126/2026 arts. 1, 3.1: «únicamente la retribución en dinero»; car-only pay without cash wage enters the statutory group minimum base once via companyCarListPrice.
  let group ← (adult.getObjValAs? Nat "contributionGroup").toOption
  let pension ← if TaxKernel.K.«pension».has adult then ESTax.optionalCentsField adult "pension" else some 0
  let compatible := pension == 0 || (pension > 0 && TaxKernel.K.«esCompatibleWidowhoodPension».bool adult) -- LGSS art. 223.1: «compatible con cualesquiera rentas de trabajo».
  if !TaxKernel.K.«esFullYearFullTime».bool adult || group < 4 || group > 7 || paid < 0 || agreed < 0 ||
      TaxKernel.K.«selfEmployment».int adult != 0 || !compatible then none
  else some (pos (max agreed minimum - paid)) -- LGSS art. 147.1 and ET art. 26.1: the cash minimum is not replaced by remuneration in kind.

private def carCashScope (g : CanonGlobal) : List String :=
  if g.entity == .company || (annualCashMinimum? g.year).isNone then [] else
  (((TaxKernel.K.«adults».arr (hhJ g)).toList).zipIdx).filterMap fun (adult, index) =>
    if ESTax.centsField adult "companyCarListPrice" ≤ 0 ||
        (TaxKernel.K.«wages».has adult && ESTax.optionalCentsField adult "wages" != some 0) then none
    else
      let full := (adult.getObjValAs? Bool "esFullYearFullTime").toOption.getD (TaxKernel.K.«esFullYearFullTime».bool g.raw)
      if (ESTax.optionalCentsField adult "pension").getD 0 ≤ 0 then
        if TaxKernel.K.«esFullYearFullTime».bool adult then some s!"2100/2200 ET art. 26.1, adult {index + 1}: car use with no reported cash wage cannot establish lawful all-in-kind pay. Full-year ordinary contributions are a lower bound; confirm the cash remuneration due and the 30% limit on salary in kind (grade C)"
        else some s!"2100/2200 ET art. 26.1, adult {index + 1}: car use without a reported cash wage does not establish full-year full-time employment. Confirm employment, period, schedule, group and cash pay due before relying on the contribution estimate (grade C)"
      else some (if full then -- ET art. 26.1: «ni dar lugar a la minoración de la cuantía íntegra en dinero del salario mínimo interprofesional».
        s!"2100/2200 ET art. 26.1, adult {index + 1}: full-year full-time employment declared with a pension and a car but no cash wage reported. The car cannot replace the statutory cash wage; confirm cash pay due and pension compatibility before treating contributions as final (grade C)"
      else
        s!"2100/2200 ET art. 26.1, adult {index + 1}: a pension and a car without reported cash wages do not establish full-year full-time employment. Confirm whether the car remunerates current employment, the employment period, hours and contribution group before relying on the contribution estimate (grade C)")

def withEmploymentSscScope (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ carCashScope g ++
      (if g.entity != .company && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun adult =>
          TaxKernel.K.«terminationPayment».int adult > 0 && (ordinaryDismissalPitExcess? adult).isNone) then
        ["1100 LIRPF art. 7(e), RIRPF art. 1: no dismissal exemption assumed (grade C). For an ordinary resident's court-confirmed unfair dismissal, declare esDismissalCourtConfirmedUnfair, esDismissalEffectiveSeparationConfirmed and the documented compulsory part of the payment in esDismissalSscExemptAmount. Current-year wages and service years do not establish the award. Other dismissal cases need separate assessment."]
      else []) ++
      (if g.entity != .company && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun adult =>
          TaxKernel.K.«terminationPayment».int adult > 0 && (dismissalSscExcess? g.year adult).isNone) then
        ["2100/2200 LGSS art. 147.2(c): dismissal contribution adjustment not computed (grade C); check the exemption amount and the applicable payroll periods and bases"]
      else []) ++
      (if g.entity != .company && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun adult =>
          (dismissalSscExcess? g.year adult).getD 0 > 0 && !TaxKernel.K.«esDismissalSscAnnualWageReplay».bool adult) then
        ["2100/2200 LGSS art. 147.1/.2(c): only documented mandatory compensation is excluded; annual allocation is an estimate unless the applicable payroll periods and bases are confirmed (grade C)"]
      else []) ++
      (if g.entity != .company && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun adult =>
          (adult.getObjVal? TaxKernel.K.«esOrdinaryContractAnnualCashPay».name).isOk == false && (cashPayShortfall? g.year adult).getD 0 > 0) then
        ["2100/2200 LGSS art. 147.1: contributions use the statutory cash minimum before benefits in kind; a higher contractual wage or nonuniform monthly settlements can change the result (grade C)"]
      else []) ++
      (if g.entity != .company && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun adult =>
          TaxKernel.K.«esOrdinaryContractAnnualCashPay».has adult && (cashPayShortfall? g.year adult).isNone) then
        ["2100/2200 LGSS arts. 147.1 and 223.1: contractual cash-pay adjustment not computed (grade C); requires 2025/2026, an ordinary full-year full-time group 4–7 job, actual and contractual cash pay in whole euros, uniform monthly settlements, no self-employment, and no pension except an expressly confirmed compatible widowhood pension"]
      else []) }

/-! model review, 2 Dec 2026. Income stated on a child under the ordinary income keys `dividends`, `interest` or
`unearnedIncome` (before: read by no rule, so the income was untaxed; only `childInvestmentIncome` was read). One rule
set per child: the first of the three keys present leads and takes the child's whole investment income. -/
def kidKeys : List String := ["dividends", "interest", "unearnedIncome"]
def kidLead (c : Json) (k : String) : Bool := (kidKeys.find? (fun q => has c q)) == some k
def kidDiv (c : Json) : Int := max 0 (TaxKernel.K.«dividends».int c)
def kidOrd (c : Json) : Int := max 0 (TaxKernel.K.«interest».int c) + max 0 (TaxKernel.K.«unearnedIncome».int c)
def kidAll (c : Json) : Int := kidDiv c + kidOrd c
def kidRulesFor (k : TaxKernel.InputKey) : List Rule := [
  { key := k, who := .child, name := "Rendimientos del capital del hijo (tributación individual)",
    statute := "LIRPF art. 8 (contribuyentes: personas físicas), art. 11.3 (los rendimientos del capital se atribuyen al titular de los elementos patrimoniales), art. 25; art. 82 (tributación conjunta opcional, no aplicada)",
    taxable := fun c _ => if kidLead c k.name && (true) then kidAll c else 0, acts := [.own interestDividendsSplitKey] } ]
def kidRules : List Rule := kidRulesFor TaxKernel.K.«dividends» ++ kidRulesFor TaxKernel.K.«interest» ++ kidRulesFor TaxKernel.K.«unearnedIncome»

def rules25 : List Rule := kidRules ++ [
  { key := TaxKernel.K.«esFullYearFullTime», who := .adult, name := "Base de cotización: remuneración en dinero devengada",
    statute := "LGSS art. 147.1, ET art. 26.1, RD 87/2025 y RD 126/2026 arts. 1 y 3.1: remuneración dineraria debida más retribución en especie",
    taxable := fun adult household => (cashPayShortfall? (TaxKernel.K.«year».nat household) adult).getD 0,
    acts := [.add TaxKernel.K.«wages» .ssc] },
  { key := TaxKernel.K.«investmentLoanInterest», who := .household, name := "Intereses de préstamos para invertir",
    statute := "LIRPF art. 26.1 a) (de los rendimientos del capital mobiliario solo son deducibles los gastos de administración y depósito)",
    taxable := fun h _ => TaxKernel.K.«investmentLoanInterest».int h, acts := [] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "IRPF: indemnización por despido por encima de la exenta",
    statute := "LIRPF art. 7 e); ET art. 56.1; RIRPF art. 1: indemnización obligatoria por despido improcedente y desvinculación efectiva; límite exento de 180.000 euros",
    taxable := fun adult _ => (ordinaryDismissalPitExcess? adult).getD (pos (TaxKernel.K.«terminationPayment».int adult)),
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Cotización sobre indemnización por despido no obligatoria",
    statute := "LGSS art. 147.2 c) (exenta de cotización hasta la cuantía obligatoria del Estatuto de los Trabajadores)",
    taxable := fun adult household => (dismissalSscExcess? (TaxKernel.K.«year».nat household) adult).getD 0,
    acts := [.add TaxKernel.K.«wages» .ssc] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "IRPF: contribuciones empresariales a planes de pensiones por encima del límite",
    statute := "LIRPF art. 17.1 e) (imputadas como rendimiento del trabajo), art. 51 y 52.1 (reducción: el menor del 30 % de los rendimientos netos del trabajo y 1.500 EUR incrementados en 8.500 EUR por contribuciones empresariales)",
    taxable := fun a h => if ESTax.employerPlanCents ((h.getObjValAs? Nat "year").toOption.getD 2025) a > 0 then 0 else match a.getObjValAs? Bool "taxResident" with
      | .ok false => 0 -- TRLIRNR art. 24.1: the IRNR employment line uses gross income without resident reductions.
      | _ => let x := TaxKernel.K.«employerPensionContribution».int a;
        pos (x - min 10000 (bp (TaxKernel.K.«wages».int a + x) 3000)), acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Cotización sobre contribuciones empresariales a planes de pensiones",
    statute := "LGSS art. 147.1 (las contribuciones a planes de pensiones forman parte de la base de cotización)",
    taxable := fun a _ => if ESTax.centsField a "employerPensionContribution" > 0 then max 1 (TaxKernel.K.«employerPensionContribution».int a) else 0,
    acts := [.pensionPayroll] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Retribución en especie: uso de vehículo",
    statute := "LIRPF art. 43.1.1º b) (20 % anual del coste de adquisición); RIRPF art. 48 bis (reducción 30 % para vehículos eléctricos); LGSS art. 147",
    taxable := fun adult _ => ESTax.bpOf (if TaxKernel.K.«carFuelType».str adult == "electric" then 1400 else 2000)
      (ESTax.centsField adult "companyCarListPrice"), -- LIRPF art. 43.1.1.º(b): «el 20 por ciento anual del coste».
    acts := [.wagesCents] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "IRPF: entrega de acciones a trabajadores",
    statute := "LIRPF art. 42.3 f) (exenta hasta 12.000 EUR anuales en oferta en iguales condiciones a toda la plantilla; 50.000 EUR en empresas emergentes), art. 17",
    taxable := fun a _ => let x := TaxKernel.K.«employeeShareBenefit».int a; if TaxKernel.K.«employeeShareScheme».bool a then pos (x - 12000) else x,
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Cotización sobre entrega de acciones a trabajadores",
    statute := "LGSS art. 147.1 (las remuneraciones en especie forman parte de la base de cotización)",
    taxable := fun a _ => TaxKernel.K.«employeeShareBenefit».int a,
    acts := [.add TaxKernel.K.«wages» .ssc] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Rendimientos del hijo menor (tributación individual)",
    statute := "LIRPF art. 8 (contribuyentes: personas físicas), art. 11.3; art. 82 (tributación conjunta opcional, no aplicada)",
    taxable := fun c _ => TaxKernel.K.«childInvestmentIncome».int c, acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Rendimientos del trabajo del hijo",
    statute := "LIRPF art. 8, art. 17",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Retribuciones al hijo deducibles en la actividad económica",
    statute := "LIRPF art. 30.2.4ª (retribuciones a hijos menores que trabajen habitualmente en la actividad, con contrato y afiliación, por el importe de mercado)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c then TaxKernel.K.«childEarnings».int c else 0, acts := [.sub TaxKernel.K.«selfEmployment» .income] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := TaxKernel.K.«buyerConnected», name := "Valor de transmisión no inferior al de mercado",
    statute := "LIRPF art. 35.2 (prevalece el valor normal de mercado si es superior al satisfecho), art. 41 (operaciones vinculadas)",
    rw := connectedRw 10000 false },
  { key := TaxKernel.K.«acquiredBy», name := "Valor de adquisición en adquisiciones lucrativas",
    statute := "LIRPF art. 36 (valor a efectos del Impuesto sobre Sucesiones y Donaciones), art. 33.3 b) (no hay ganancia por causa de muerte)",
    rw := basisRw true true true },
  { key := TaxKernel.K.«donatedToCharity», name := "Donación de bienes a entidades sin fines lucrativos",
    statute := "Ley 49/2002 art. 19 (deducción 80 % de los primeros 250 EUR y 40 % del resto), art. 23 (exentas las ganancias derivadas de los donativos), art. 18 (valor contable o de mercado)",
    rw := charityRw true true } ]

def disp26 : List DispRule := disp25

/-! Value of a residence meeting the Madrid inheritance and five-year retention conditions. -/
def transfer25 : List TransferRule := [
  { key := TaxKernel.K.«qualifyingHomeValue», name := "Qualifying inherited residence value",
    statute := "Madrid DLeg 1/2010 art. 21(1)(4), https://www.boe.es/buscar/act.php?id=BOCM-m-2010-90068 (95 percent of qualifying main-home value, reduction capped at EUR 123000 per recipient; five-year retention)",
    rw := fun _ xs => xs.map (fun j =>
      let r := TaxKernel.K.«relation».str j
      let eligible := TaxKernel.K.«kind».str j == "inheritance" &&
        (r == "spouse" || r == "parent" || r == "child" || r == "grandchild" ||
          ((r == "sibling" || r == "nieceNephew") && TaxKernel.K.«recipientAge».int j > 65))
      let value := min (pos (TaxKernel.K.«qualifyingHomeValue».int j)) (pos (TaxKernel.K.«value».int j))
      let cut := if eligible then min 123000 (value * 95 / 100) else 0
      let j' := if cut == 0 then j else TaxKernel.K.«value».setInt j (TaxKernel.K.«value».int j - cut)
      if cut > 0 && TaxKernel.K.«assessed».has j then TaxKernel.K.«assessed».setInt j' (pos (TaxKernel.K.«assessed».int j - cut)) else j') } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  let wrapped := wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
  { base := withEmploymentSscScope wrapped.base,
    years := wrapped.years.map withEmploymentSscScope }
def model (m : GlobalModel) : GlobalModel := withEmploymentSscScope (wrapTransfer transfer25 (wrap rules25 disp25 m))

end EsGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : EsGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : EsGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : EsGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : EsGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : EsGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : EsGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard EsGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard EsGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (EsGlobal.HouseholdConcepts.arr (EsGlobal.HouseholdConcepts.hhJ (EsGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (EsGlobal.HouseholdConcepts.num a "selfEmployment", EsGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (EsGlobal.HouseholdConcepts.arr (EsGlobal.HouseholdConcepts.hhJ (EsGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (EsGlobal.HouseholdConcepts.num a "selfEmployment", EsGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (EsGlobal.HouseholdConcepts.arr (EsGlobal.HouseholdConcepts.hhJ (EsGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (EsGlobal.HouseholdConcepts.num a "selfEmployment", EsGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end

-- B9 pinned figures (O2C, 13 Dec 2026): 2026 path (rules26 = rules25, disp26 = disp25, transfer26 = transfer25); expected values worked out by hand from the cited texts
namespace EsGlobal.HouseholdConcepts
open Lean

private def pjB9 (s : String) : Json := (Json.parse s).toOption.getD Json.null

-- provenance: statute (LIRPF art. 7.e, law/lirpf_boe_20261211.html sha256 412cc324…: «tendrá como límite la cantidad de 180.000 euros»; compulsory amount 200,000.00 > 180,000, payment 254,321: taxable 254,321 - 180,000 = 74,321)
#guard ordinaryDismissalPitExcess? (pjB9 "{\"taxResident\":true,\"esDismissalCourtConfirmedUnfair\":true,\"esDismissalEffectiveSeparationConfirmed\":true,\"terminationPayment\":254321,\"esDismissalSscExemptAmount\":200000}") == some 74321
-- provenance: statute (LIRPF art. 7.e: below the 180,000 limit the compulsory amount 150,000 is exempt in full: 254,321 - 150,000 = 104,321)
#guard ordinaryDismissalPitExcess? (pjB9 "{\"taxResident\":true,\"esDismissalCourtConfirmedUnfair\":true,\"esDismissalEffectiveSeparationConfirmed\":true,\"terminationPayment\":254321,\"esDismissalSscExemptAmount\":150000}") == some 104321
-- provenance: statute (RD 126/2026 art. 3.1, law/boe_smi_2026.html sha256 73f3055f…: «17 094 euros» a year)
#guard annualCashMinimum? 2026 == some 17094
-- provenance: statute (RD 126/2026 arts. 1, 3.1 and ET art. 26.1: 40-hour full-time job, cash wage 15,321, no agreed pay given: shortfall 17,094 - 15,321 = 1,773)
#guard cashPayShortfall? 2026 (pjB9 "{\"wages\":15321,\"hoursPerWeek\":40,\"contributionGroup\":5,\"esFullYearFullTime\":true}") == some 1773
-- provenance: statute (RD 126/2026 art. 3.1 is the full-time (40 h) minimum: at 39 declared hours with no agreed pay the model takes no shortfall)
#guard cashPayShortfall? 2026 (pjB9 "{\"wages\":15321,\"hoursPerWeek\":39,\"contributionGroup\":5,\"esFullYearFullTime\":true}") == none

private def ruleB9 (n : String) (a h : Json) : Option Int := (rules26.find? (·.name == n)).map (·.taxable a h)

-- provenance: statute (LIRPF art. 52.1, law/lirpf_boe_20261211.html: «b) 1.500 euros anuales … 1.º En 8.500 euros anuales … contribuciones empresariales» = 10,000 cap; wages 30,000 + contribution 12,345 = 42,345, 30 % = 12,703 > 10,000: excess 12,345 - 10,000 = 2,345)
#guard ruleB9 "IRPF: contribuciones empresariales a planes de pensiones por encima del límite" (pjB9 "{\"impatriateRegime\":true,\"wages\":30000,\"employerPensionContribution\":12345}") (pjB9 "{\"year\":2026}") == some 2345
-- provenance: statute (LIRPF art. 52.1.a: «30 por 100 de la suma de los rendimientos netos del trabajo»; wages 20,000 + 9,000 = 29,000, 30 % = 8,700 < 10,000: excess 9,000 - 8,700 = 300)
#guard ruleB9 "IRPF: contribuciones empresariales a planes de pensiones por encima del límite" (pjB9 "{\"impatriateRegime\":true,\"wages\":20000,\"employerPensionContribution\":9000}") (pjB9 "{\"year\":2026}") == some 300
-- provenance: statute (LIRPF art. 43.1.1.º b): «el 20 por ciento anual del coste»; list price 31,234.57 EUR = 3,123,457 cents × 20 % = 624,691.4 -> 624,691 cents)
#guard ruleB9 "Retribución en especie: uso de vehículo" (pjB9 "{\"companyCarListPrice\":31234.57}") (pjB9 "{\"year\":2026}") == some 624691
-- provenance: statute (RIRPF art. 48 bis: electric vehicle value reduced by 30 %, 20 % × 0.7 = 14 %; 3,123,457 cents × 14 % = 437,283.98 -> 437,284 cents)
#guard ruleB9 "Retribución en especie: uso de vehículo" (pjB9 "{\"companyCarListPrice\":31234.57,\"carFuelType\":\"electric\"}") (pjB9 "{\"year\":2026}") == some 437284
-- provenance: statute (LIRPF art. 42.3.f, law/lirpf_boe_20261211.html: «de 12.000 euros anuales, siempre que la oferta se realice en las mismas condiciones para todos los trabajadores»; 15,321 - 12,000 = 3,321)
#guard ruleB9 "IRPF: entrega de acciones a trabajadores" (pjB9 "{\"employeeShareScheme\":true,\"employeeShareBenefit\":15321}") (pjB9 "{\"year\":2026}") == some 3321

-- provenance: statute (LIRPF art. 35.2: market value prevails only when higher than the price; price 100,005 above market value 100,000 is kept)
#guard (((disp26.find? (·.key.name == "buyerConnected")).map (fun r => (r.rw (pjB9 "{\"buyerConnected\":true,\"marketValueAtDisposal\":100000,\"proceeds\":100005,\"cost\":50000}")).1.map (TaxKernel.K.«proceeds».int ·))).join == some 100005)
-- provenance: statute (LIRPF art. 35.2: price 90,000 below market value 100,000 is replaced by 100,000)
#guard (((disp26.find? (·.key.name == "buyerConnected")).map (fun r => (r.rw (pjB9 "{\"buyerConnected\":true,\"marketValueAtDisposal\":100000,\"proceeds\":90000,\"cost\":50000}")).1.map (TaxKernel.K.«proceeds».int ·))).join == some 100000)

private def trB9 (rec : String) : List Int :=
  match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (transfer26.headD { key := TaxKernel.K.«qualifyingHomeValue», name := "", statute := "", rw := fun _ xs => xs }).rw g [pjB9 rec] |>.map (TaxKernel.K.«value».int ·)
    | .error _ => [])
  | .error _ => []

-- provenance: statute (Madrid DLeg 1/2010 art. 21.4, law/madrid_dleg1_2010_20261211.txt sha256 e03fa349…: «una reducción del 95 por 100 con el límite de 123.000 euros para cada sujeto»; home 200,000 × 95 % = 190,000 > 123,000: value 300,000 - 123,000 = 177,000)
#guard trB9 "{\"kind\":\"inheritance\",\"relation\":\"child\",\"qualifyingHomeValue\":200000,\"value\":300000}" == [177000]
-- provenance: statute (Madrid DLeg 1/2010 art. 21.4: home 101,234 × 95 % = 96,172.3 -> 96,172 (floor) < 123,000: value 300,000 - 96,172 = 203,828)
#guard trB9 "{\"kind\":\"inheritance\",\"relation\":\"child\",\"qualifyingHomeValue\":101234,\"value\":300000}" == [203828]
-- provenance: statute (Madrid DLeg 1/2010 art. 21.4: «pariente colateral mayor de sesenta y cinco años»; sibling aged 66 qualifies: 300,000 - 96,172 = 203,828)
#guard trB9 "{\"kind\":\"inheritance\",\"relation\":\"sibling\",\"recipientAge\":66,\"qualifyingHomeValue\":101234,\"value\":300000}" == [203828]
-- provenance: statute (Madrid DLeg 1/2010 art. 21.4: a sibling aged exactly 65 is not «mayor de sesenta y cinco años»: no reduction)
#guard trB9 "{\"kind\":\"inheritance\",\"relation\":\"sibling\",\"recipientAge\":65,\"qualifyingHomeValue\":101234,\"value\":300000}" == [300000]
-- provenance: property (schema: a malformed or non-positive rate in `name*bp` falls back to full inclusion, 10000 bp)
#guard fieldRate "pension*abc" == ("pension", 10000)
#guard fieldRate "pension*0" == ("pension", 10000)

end EsGlobal.HouseholdConcepts
