import TaxKernel.Global
import IeTax.Model
import IeTax.Household
import IeGlobal.EmploymentEmoluments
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

namespace IeGlobal.HouseholdConcepts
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

/-- Single-payment facts for the SWCA2005 s.13 employee share calculation.
Active when `employeeSharePaymentMonth` (1..12) is supplied and any supplied
`employeeShareCashPayWeekCents` is nonnegative. -/
def hasDatedSharePayment (a : Json) : Bool :=
  match (a.getObjValAs? Int "employeeSharePaymentMonth").toOption with
  | some month =>
    month >= 1 && month <= 12 &&
      match (a.getObjValAs? Int "employeeShareCashPayWeekCents").toOption with
      | some cash => cash >= 0
      | none => true
  | none => false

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
  /-- income tax and employee contributions, excluding employer charges -/
  | pitEmployee
  /-- taxes on income, social contributions and payroll -/
  | income
  /-- every heading -/
  | every
  /-- social contributions and payroll only -/
  | ssc
  deriving BEq, Inhabited

def Heads.sel : Heads → Charge → Bool
  | .pit, c => c.oecd == .pit
  | .pitEmployee, c => c.oecd == .pit || c.oecd == .incomeOther || c.oecd == .sscEmployee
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
  /-- a married couple assessed as two single persons without attributing qualifying children to either spouse
  for single-parent reliefs (TCA 1997 s. 1016, s. 462B(1)(c), s. 15(2)) -/
  | separateNoChildren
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

/-- not in the input registry: declared here (`registered := false`) -/
def employeeSharePaymentMonthKey : TaxKernel.InputKey := ⟨"employeeSharePaymentMonth", .count, "month of payment, 1-12", .unknown, false⟩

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
    let h' := if r.who == .child && adultFields.contains field then addTo h 0 field x else addTo h ai field x
    -- TCA787A(1),983 and123(4): preserve the same-employer PRSA limit
    -- before Schedule E amounts enter wages. Share issuer identity is not inferred.
    let h' := if r.who == .adult && field == "wages" &&
        (r.key.name == TaxKernel.K.«employerHousingValue».name || r.key.name == TaxKernel.K.«terminationPayment».name ||
          r.key.name == TaxKernel.K.«employeeShareBenefit».name) then
      -- FA2024 s.12 / TCA787A(1): "100 per cent ... from that employer".
      -- An explicit limit includes actual same-employer shares; otherwise retain
      -- the original limit for both income tax and employer payroll, in both years.
      let original := ((TaxKernel.K.«adults».arr h).toList)[ai]?.getD Json.null
      let capIncome := IeGlobal.EmploymentEmoluments.prsaEmoluments original
      mapIdx h' "adults" ai (fun a =>
        let a := TaxKernel.K.«employerPrsaSameEmployerEmoluments».setInt a capIncome
        if r.key.name == TaxKernel.K.«employeeShareBenefit».name then a else setI a r.key 0) else h'
    let g' := withHh g h'
    -- SWCA2005 s.2 includes share remuneration in employee reckonable earnings;
    -- s.13(2)(da)(iii) removes it for employer contributions only. Without dated
    -- payment facts, retain the model's annual payroll profile and insurance inputs.
    let hd := if r.key.name == TaxKernel.K.«employeeShareBenefit».name && !hasDatedSharePayment person then
      Heads.pitEmployee else hd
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
  | .separateNoChildren =>
    match (TaxKernel.K.«adults».arr h).toList with
    | a0 :: a1 :: _ =>
      let g1 := withHh g (((h.setObjVal! TaxKernel.K.«adults».name (Json.arr #[a0])).setObjVal! TaxKernel.K.«married».name (Json.bool false)).setObjVal! TaxKernel.K.«children».name (Json.arr #[]))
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
  if rs.isEmpty && ds.isEmpty then m else
    { m with
      families := m.families ++ [family m rs ds]
      unsupported := fun args g => m.unsupported args g ++
        (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«employeeShareBenefit».int a > 0 &&
            !TaxKernel.K.«employeeShareScheme».bool a && !hasDatedSharePayment a) then
          ["Employee share remuneration: SWCA2005 s.2 includes the gain in employee reckonable earnings; employer PRSI is excluded by s.13(2)(da)(iii). Payment facts are missing, so employee PRSI uses the existing annual equal-pay profile and insurance inputs, not an exact option-exercise payroll calculation. Supply employeeSharePaymentMonth (1-12), and optionally employeeShareCashPayWeekCents and employeeSharePrsiClassA, for the dated single-week Class A calculation replacing the annual share contribution."]
         else []) }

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

end IeGlobal.HouseholdConcepts

namespace IeGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Ireland (Taxes Consolidation Act 1997; irishstatutebook.ie, revenue.ie) -/

/-- TCA 1997 s. 121 (2), Table A (business km up to 26,000): A1 0 g/km 15 % (from 2026), A up to 59 g/km 22.5 %, B 60-99
26.25 %, C 100-139 30 %, D 140-179 33.75 %, E 180+ 37.5 %. Temporary reductions of the original market value: 10,000 EUR for
categories A1-D in 2023-2026 (none for E); electric cars a further 35,000 EUR to 2025 and 20,000 EUR in 2026 (Revenue TDM
Part 05-01-01b paras. 4.1.3, 6.3.1, Finance Act 2025). -/
def ieCar (evRed : Int) (a1 : Bool) (a : Json) : Int :=
  let fuel := TaxKernel.K.«carFuelType».str a
  let co2 := if TaxKernel.K.«carCo2».has a then TaxKernel.K.«carCo2».int a else (if fuel == "electric" || fuel == "hydrogen" then 0 else 140)
  let ev := fuel == "electric" || fuel == "hydrogen" || co2 == 0
  let red := if co2 ≥ 180 then 0 else 10000 + (if ev then evRed else 0)
  let omv := pos (TaxKernel.K.«companyCarListPrice».int a - red)
  let r := if a1 && co2 == 0 then 1500 else if co2 < 60 then 2250 else if co2 < 100 then 2625 else if co2 < 140 then 3000
    else if co2 < 180 then 3375 else 3750
  pos (bp omv r - pos (TaxKernel.K.«carEmployeeContribution».int a))

/-- TCA 1997 s. 123, s. 201 (1) (a), (5) (a)-(b) (i), (8); Revenue.ie basic-exemption.aspx (published 24 April 2026):
basic exemption is €10,160 + €765 per complete year of service, subject to the €200,000 lifetime limit.
Under s. 201 (5) (b) (i), two or more payments in respect of the same office/employment or associated employers are
aggregated as a single payment, with the basic exemption deducted from the earlier year first (`priorTerminationPayment`).
Prior lifetime termination exemptions from earlier employments (`priorTerminationExemptionUsed`) reduce the €200,000 cap. -/
def ieTerminationTaxable (a : Json) : Int :=
  IeGlobal.EmploymentEmoluments.terminationTaxable a

/-- SWCA2005 ss.2,13(2)(b),(db),(da)(iii): qualifying share remuneration is
employee reckonable earnings; the share reduction in (da) applies only to employers.
Actual Class A status, one award's payment month, and that week's other reckonable pay
in cents are declared separately. No annual averaging is applied to this dated award.
SW(MP)A2024 s.3 Table rows1/4: "4.1 per cent", "4.2 per cent", "4.35 per cent";
changes "on and from 1 October" 2025 and 2026. Weekly credit uses the existing s.13 rule. -/
def ieSharePrsi (is2026 : Bool) (a h : Json) : Int :=
  if TaxKernel.K.«employeeShareScheme».bool a then 0 else
  let shares := 100 * pos (TaxKernel.K.«employeeShareBenefit».int a)
  if shares <= 0 then 0 else
  let classA : Bool :=
    match (a.getObjValAs? Bool "employeeSharePrsiClassA").toOption with
    | some b => b
    | none =>
      match parseCanon h with
      | .ok c =>
        let idx := (((TaxKernel.K.«adults».arr h).toList).zipIdx.find? (fun (x, _) => x.compress == a.compress)).map (·.2) |>.getD 0
        match (IeTax.mkHH c).persons[idx]? with
        | some p => !(p.age < 16 || (p.age >= 66 && !p.prsiContinuing) || p.director || p.prsiClassJ)
        | none => true
      | .error _ =>
        let age : Int := match (a.getObjValAs? Int "age").toOption with | some v => v | none => 35
        !(age < 16 || age >= 66 || TaxKernel.K.«director».bool a || TaxKernel.K.«ieDirector».bool a || TaxKernel.K.«ieDirector».bool h || TaxKernel.K.«prsiClassJ».bool a)
  if !classA then 0 else
  match (a.getObjValAs? Int "employeeSharePaymentMonth").toOption with
  | some month =>
    if month < 1 || month > 12 then 0 else
    let cashOpt := (a.getObjValAs? Int "employeeShareCashPayWeekCents").toOption
    let cash := match cashOpt with
      | some c => c
      | none => 100 * pos (TaxKernel.K.«wages».int a) / 52
    if cash < 0 then 0 else
    let rate := if is2026 then (if month < 10 then 420 else 435)
      else (if month < 10 then 410 else 420)
    let before := divR .halfUp (IeTax.prsiWeekX rate cash) 60000
    let after := divR .halfUp (IeTax.prsiWeekX rate (cash + shares)) 60000
    divR .halfUp (pos (after - before)) 100
  | none => 0

/-! model review, 2 Dec 2026. Income stated on a child under the ordinary income keys `dividends`, `interest` or
`unearnedIncome` (before: read by no rule, so the income was untaxed; only `childInvestmentIncome` was read). One rule
set per child: the first of the three keys present leads and takes the child's whole investment income. -/
def kidKeys : List String := ["dividends", "interest", "unearnedIncome"]
def kidLead (c : Json) (k : String) : Bool := (kidKeys.find? (fun q => has c q)) == some k
def kidDiv (c : Json) : Int := max 0 (TaxKernel.K.«dividends».int c)
def kidOrd (c : Json) : Int := max 0 (TaxKernel.K.«interest».int c) + max 0 (TaxKernel.K.«unearnedIncome».int c)
def kidAll (c : Json) : Int := kidDiv c + kidOrd c
/-- TCA 1997 ss. 794-795: income paid to or for an unmarried minor child under a settlement (including a gift) made by
the parent is the parent's income; the gift is stated by `incomeFromParentGift` on the child. Otherwise the income is
the child's own (s. 15: every individual; personal tax credit s. 461). -/
def ieKidParent (c : Json) : Bool := TaxKernel.K.«age».int c < 18 && TaxKernel.K.«incomeFromParentGift».bool c
def kidRulesFor (k : TaxKernel.InputKey) : List Rule := [
  { key := k, who := .child, name := "Income of a minor child under a parent's settlement (interest)",
    statute := "TCA 1997 ss. 794, 795 (income paid to or for an unmarried minor child under a settlement made by the parent is the parent's income)",
    taxable := fun c _ => if kidLead c k.name && (ieKidParent c) then kidOrd c else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := k, who := .child, name := "Income of a minor child under a parent's settlement (dividends)",
    statute := "TCA 1997 ss. 794, 795 (income paid to or for an unmarried minor child under a settlement made by the parent is the parent's income)",
    taxable := fun c _ => if kidLead c k.name && (ieKidParent c) then kidDiv c else 0, acts := [.add TaxKernel.K.«dividends» .pit] },
  { key := k, who := .child, name := "The child's own income tax on its investment income",
    statute := "TCA 1997 s. 15 (income tax charged on every individual), s. 461 (personal tax credit), s. 261 (DIRT), ss. 794-795 not in point",
    taxable := fun c _ => if kidLead c k.name && (!ieKidParent c) then kidAll c else 0, acts := [.own interestDividendsSplitKey] } ]
def kidRules : List Rule := kidRulesFor TaxKernel.K.«dividends» ++ kidRulesFor TaxKernel.K.«interest» ++ kidRulesFor TaxKernel.K.«unearnedIncome»

def ieRules (evRed : Int) (a1 : Bool) : List Rule := kidRules ++ [
  { key := TaxKernel.K.«assessmentUnit», who := .household, name := "Assessment of spouses as single persons",
    statute := if a1 then
      "TCA 1997 s. 1016 (either spouse may elect to be assessed as a single person; each is then taxed on own income with the Part 1 single rate band under s. 15(2) and single credits), s. 462B(1)(c) (single person child carer credit and Part 2 band excluded for married persons living together), s. 1017 (joint assessment otherwise)"
      else "TCA 1997 s. 1016 (either spouse may elect to be assessed as a single person; each is then taxed on own income with the single person's credits and band), s. 1017 (joint assessment otherwise); the children are attached to the first adult",
    taxable := fun h _ => if TaxKernel.K.«assessmentUnit».str h == "separate" && TaxKernel.K.«married».bool h then 1 else 0,
    acts := [if a1 then .separateNoChildren else .separate] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Profits of farming",
    statute := "TCA 1997 s. 655 (farming is a trade, taxed under Case I of Schedule D); s. 657 (income averaging, an election, not applied)",
    taxable := fun a _ => TaxKernel.K.«farmIncome».int a, acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Profits of a trade or profession (Case I/II)",
    statute := "TCA 1997 s. 18 (Schedule D Cases I and II), s. 81 (deductions); PRSI Class S, USC",
    taxable := fun a _ => let r := TaxKernel.K.«businessRevenue».int a; pos (r - TaxKernel.K.«businessCosts».int a), acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Termination payment above the basic exemption",
    statute := "TCA 1997 s. 123, s. 201 (5) (a)-(b) (i), (8) (basic exemption 10,160 EUR plus 765 EUR per complete year of service, 200,000 EUR lifetime limit; same/associated-employer instalments aggregated with exemption deducted in earlier year first via priorTerminationPayment); exempt from PRSI",
    taxable := fun a _ => ieTerminationTaxable a, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Retirement lump sum between 200,000 and 500,000 EUR",
    statute := "TCA 1997 s. 790AA (first 200,000 EUR tax-free; the next 300,000 EUR at the standard rate of 20 %)",
    taxable := fun a _ => TaxKernel.K.«retirementLumpSum».int a, acts := [.scale "Tax on retirement lump sum" [(0, 0), (200000, 2000), (500000, 0)] 10000] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Retirement lump sum above 500,000 EUR",
    statute := "TCA 1997 s. 790AA (the excess over 500,000 EUR is taxed as income at the marginal rate)",
    taxable := fun a _ => pos (TaxKernel.K.«retirementLumpSum».int a - 500000), acts := [.add TaxKernel.K.«pension» .pit] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Employer contributions to an approved scheme",
    statute := "TCA 1997 s. 118 (5) (no benefit-in-kind charge on employer contributions to approved schemes); SSA 2005 s. 2 (no PRSI)",
    taxable := fun a _ => TaxKernel.K.«employerPensionContribution».int a, acts := [] },
  -- TCA 1997 s.118B(1), (2)(b), inserted FA2008 s.21, amended FA2013 s.13(d):
  -- "Any amount of remuneration forgone ... not exempt ... by virtue of paragraph (a)"
  -- is "the payment of emoluments by an employer". Applies in both 2025 and 2026.
  -- Input is contractual remuneration due, surrendered for employer pension funding,
  -- not already in wages; it is not the employer's ordinary contribution amount.
  -- Pension funding is not a transport-pass, approved-share or bicycle benefit under (2)(a).
  -- SWCA 2005 ss.2,13(1),(2)(d),(db),(e): "emoluments derived from insurable employment";
  -- contributions are payable by "employed contributors and their employers";
  -- "payment" includes a notional payment. Applies to both 2025 and 2026.
  -- https://revisedacts.lawreform.ie/eli/2005/act/26/revised/en/html (1 October 2026).
  -- Revenue TDM 05-01-01k para.2.2 (November 2025): "remains taxable in full on their 'gross' income".
  -- https://www.revenue.ie/en/tax-professionals/tdm/income-tax-capital-gains-tax-corporation-tax/part-05/05-01-01k.pdf
  { key := TaxKernel.K.«employerPensionRemunerationForgone», who := .adult,
    name := "Remuneration exchanged for employer pension funding",
    statute := "TCA 1997 s.118B(1), (2)(b); FA2008 s.21; FA2013 s.13(d); SWCA 2005 ss.2,13(1),(2)(d),(db),(e): contractual remuneration forgone for employer pension funding is deemed payment of emoluments; amount supplied excludes wages already reported; income tax, USC and ordinary employment contributions under the supplied employment facts",
    taxable := fun a _ => pos (TaxKernel.K.«employerPensionRemunerationForgone».int a),
    acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Benefit in kind: company car",
    statute := "TCA 1997 s. 121 (2)-(3) (original market value less the temporary reductions, 10,000 EUR for categories A1-D and for electric cars a further 35,000 EUR to 2025 and 20,000 EUR in 2026, times the percentage of the CO2 category; category A1 15 % from 2026); Revenue TDM Part 05-01-01b paras. 4.1.3, 4.1.4, 6.3.1; USC and PRSI on the benefit",
    taxable := fun a _ => ieCar evRed a1 a, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Gains from employee share options and awards",
    statute := "TCA 1997 s. 128 (gain on exercise of a share option is income), s. 112 (awards of shares are emoluments); s. 128F (KEEP options exempt on exercise); SWCA2005 ss.2,13: employee PRSI applies, employer share remuneration excluded under13(2)(da)(iii); undated inputs use existing annual payroll profile",
    taxable := fun a _ => if TaxKernel.K.«employeeShareScheme».bool a then 0 else TaxKernel.K.«employeeShareBenefit».int a, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := employeeSharePaymentMonthKey, who := .adult, name := "Employee PRSI on share remuneration",
    statute := "SWCA2005 ss.2,13(2)(b),(db),(da)(iii); SW(MP)A2024 s.3 Table rows1/4: dated single-week Class A employee PRSI on share remuneration; employer share exclusion retained",
    taxable := fun a h => ieSharePrsi a1 a h,
    acts := [.levy .sscEmployee .entity .social "Employee PRSI on share remuneration" 10000] },
  { key := TaxKernel.K.«tuitionPaid», who := .household, name := "Tax credit for third-level tuition fees",
    statute := "TCA 1997 s. 473A (20 % of qualifying fees capped at 7,000 EUR per individual per course, less one 3,000 EUR disregard per full-time claim; one course represented)",
    taxable := fun h _ => pos (min (TaxKernel.K.«tuitionPaid».int h) 7000 - 3000), acts := [.credit "Tuition fees credit" 2000 (-1) false] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Income of a minor child under a parent's settlement",
    statute := "TCA 1997 ss. 794, 795 (income paid to or for an unmarried minor child under a settlement made by the parent is the parent's income)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then TaxKernel.K.«childInvestmentIncome».int c else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own income tax, USC and PRSI",
    statute := "TCA 1997 s. 112 (emoluments taxed on the employee); SSA 2005",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Benefit in kind: accommodation",
    statute := "TCA 1997 ss. 118, 119 (annual value of accommodation provided by the employer is a perquisite)",
    taxable := fun a _ => TaxKernel.K.«employerHousingValue».int a, acts := [.add TaxKernel.K.«wages» .income] } ]

def rules25 : List Rule := ieRules 35000 false
def rules26 : List Rule := ieRules 20000 true

def disp25 : List DispRule := [
  { key := TaxKernel.K.«buyerConnected», name := "Disposal to a connected person",
    statute := "TCA 1997 s. 549 (2) (otherwise than by a bargain at arm's length: market value, s. 547 (4)), s. 549 (3) (a loss only against gains on disposals to the same person)",
    rw := connectedRw 0 true },
  { key := TaxKernel.K.«acquiredBy», name := "Cost of an asset received by gift, on death or from a spouse",
    statute := "TCA 1997 s. 547 (1) (a) (gift: market value), s. 573 (2) (death: market value), s. 1028 (5) (spouses: no gain, no loss)",
    rw := basisRw true true false },
  { key := TaxKernel.K.«donatedToCharity», name := "Gift of an asset to a charity",
    statute := "TCA 1997 s. 611 (no gain and no loss on a gift to a charity); s. 848A (relief by grossing up goes to the charity, not the donor)",
    rw := charityRw2 true 0 } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ieCar 35000 false (Json.mkObj [("companyCarListPrice", toJson (50000 : Int)), ("carCo2", toJson (120 : Int))]) == 12000
-- TDM para. 6.3.1 example: electric car, 2026, OMV 55,000: (55,000 - 10,000 - 20,000) x 15 % = 3,750
#guard ieCar 20000 true (Json.mkObj [("companyCarListPrice", toJson (55000 : Int)), ("carFuelType", Json.str "electric")]) == 3750
#guard ieCar 20000 true (Json.mkObj [("companyCarListPrice", toJson (50000 : Int)), ("carCo2", toJson (190 : Int))]) == 18750
-- TCA 1997 s. 201(5)(b)(i) & (8): single payment vs two-year instalments (same employment) and €200,000 lifetime cap
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ieTerminationTaxable (Json.mkObj [("terminationPayment", toJson (20350 : Int))]) == 10190
#guard ieTerminationTaxable (Json.mkObj [("terminationPayment", toJson (10176 : Int))])
     + ieTerminationTaxable (Json.mkObj [("terminationPayment", toJson (10174 : Int)), ("priorTerminationPayment", toJson (10176 : Int))]) == 10190
#guard ieTerminationTaxable (Json.mkObj [("terminationPayment", toJson (6000 : Int))])
     + ieTerminationTaxable (Json.mkObj [("terminationPayment", toJson (14350 : Int)), ("priorTerminationPayment", toJson (6000 : Int))]) == 10190
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ieTerminationTaxable (Json.mkObj [("terminationPayment", toJson (250000 : Int)), ("serviceYears", toJson (300 : Int))]) == 50000

/-! The positive value is a dwelling interest satisfying CATCA s. 86 occupancy, ownership and continued-use conditions. -/
def transfer25 : List TransferRule := [
  { key := TaxKernel.K.«qualifyingHomeValue», name := "Qualifying dwelling value",
    statute := "CATCA 2003 s. 86(2)-(4A), Revenue Notes for Guidance Part 9 (2025), https://www.revenue.ie/en/tax-professionals/documents/notes-for-guidance/cat/2025/part09.pdf (qualifying inherited dwelling exempt; prior occupation, other-home and continued-use conditions)",
    rw := fun _ xs => xs.map (fun j =>
      let cut := if TaxKernel.K.«kind».str j == "inheritance" then min (pos (TaxKernel.K.«qualifyingHomeValue».int j)) (pos (TaxKernel.K.«value».int j)) else 0
      let j' := if cut == 0 then j else TaxKernel.K.«value».setInt j (TaxKernel.K.«value».int j - cut)
      if cut > 0 && TaxKernel.K.«assessed».has j then TaxKernel.K.«assessed».setInt j' (pos (TaxKernel.K.«assessed».int j - cut)) else j') } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)
def outer (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (outerDated rules25 rules26 disp25 disp26 d)

end IeGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : IeGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : IeGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : IeGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : IeGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : IeGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : IeGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard IeGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard IeGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (IeGlobal.HouseholdConcepts.arr (IeGlobal.HouseholdConcepts.hhJ (IeGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (IeGlobal.HouseholdConcepts.num a "selfEmployment", IeGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (IeGlobal.HouseholdConcepts.arr (IeGlobal.HouseholdConcepts.hhJ (IeGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (IeGlobal.HouseholdConcepts.num a "selfEmployment", IeGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (IeGlobal.HouseholdConcepts.arr (IeGlobal.HouseholdConcepts.hhJ (IeGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (IeGlobal.HouseholdConcepts.num a "selfEmployment", IeGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end
