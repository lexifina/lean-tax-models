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

namespace InGlobal.HouseholdConcepts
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
    -- FY2025 r12/AppendixII, FormITR-3 AY2026-27 S1b: "Value of perquisites as per section 17(2)"
    -- is included in Gross Salary; G.S.R.228(E), CBDT30March2026, PDFp18.
    -- https://www.incometax.gov.in/iec/foportal/sites/default/files/2026-04/Notification_No_47_2026.pdf
    -- SHA25625ef127233492a8821e20c8e9b1cb9ef95a879ecbf2b2b367cb7bf2681064d48.
    -- FY2026 Act2025ss16(e),17(1)(a): "value ... computed in such manner as may be prescribed".
    -- Core salary includes a valid final assessment unless facts are explicitly incomplete.
    -- The same assessed accommodation is salary once; annual lease cost is not another benefit.
    let assessedHousing := (st.g.year == 2025 || st.g.year == 2026) && r.key.name == TaxKernel.K.«employerHousingValue».name &&
      TaxKernel.K.«inAssessedHousingPerquisiteConfirmed».bool p true &&
      (match p.getObjVal? TaxKernel.K.«inAssessedHousingPerquisite».name with
       | .ok (.num _) => TaxKernel.K.«inAssessedHousingPerquisite».int p >= 0 | _ => false)
    let x := if assessedHousing then 0 else r.taxable p h0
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

end InGlobal.HouseholdConcepts

namespace InGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## India (key 2025 = FY 2025-26: Income-tax Act, 1961; key 2026 = tax year 2026-27: Income-tax Act, 2025
(Act No. 30 of 2025, Gazette of India Extraordinary Part II s. 1, 21 August 2025; in force 1 April 2026, s. 536 repeals
the 1961 Act); incometaxindia.gov.in, egazette.gov.in) -/

/-- The provision of the year: the 1961 Act for key 2025, the 2025 Act for key 2026. -/
def inCite (y26 : Bool) (a b : String) : String := if y26 then b else a

def inRules (y26 : Bool) : List Rule := [
  { key := TaxKernel.K.«tuitionPaid», who := .household, name := "Tuition fees for children",
    statute := inCite y26 "Income-tax Act s. 80C (2) (xvii) (tuition fees for two children within Rs 1.5 lakh) not allowed under the default regime of s. 115BAC (2)"
      "Income-tax Act, 2025 s. 123 with Schedule XV para 1 (q) (tuition fees for two children, within ₹ 150000) not allowed under the new tax regime of s. 202 (2) (a) (xii) (no deduction under Chapter VIII other than ss. 124 (1), (2), 125 (2), 146)",
    taxable := fun h _ => TaxKernel.K.«tuitionPaid».int h, acts := [] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Lump sum from the National Pension System beyond the exempt 60 %",
    statute := inCite y26 "Income-tax Act s. 10 (12A) (60 % of the amount payable on closure or opting out of the NPS is exempt), s. 80CCD (3), s. 56 (1)"
      "Income-tax Act, 2025 s. 11 with Schedule II Sl. No. 6 (payment from the National Pension System Trust on closure or opting out, not exceeding 60 % of the amount payable, not included in total income), s. 124 (6) (a), s. 92 (1)",
    taxable := fun a _ => bp (TaxKernel.K.«retirementLumpSum».int a) 4000, acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Gratuity beyond the exempt amount",
    statute := inCite y26 "Income-tax Act s. 10 (10) (iii) (gratuity exempt up to the least of 15 days' salary for each year of service at 26 working days a month and Rs 20 lakh), s. 17 (1) (iii)"
      "Income-tax Act, 2025 s. 16 (c) (gratuity is salary), s. 19 (1) Table Sl. No. 5 (gratuity under the Payment of Gratuity Act, 1972: the amount computed under its s. 4 (2)-(3), 15 days' wages for each year of service at 26 working days, within the notified ₹ 2000000) and Sl. No. 6 (any other gratuity)",
    taxable := fun a _ => let x := TaxKernel.K.«terminationPayment».int a;
      pos (x - min 2000000 (TaxKernel.K.«wages».int a / 12 * 15 * TaxKernel.K.«serviceYears».int a / 26)),
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Employer contributions to provident fund, NPS and superannuation above Rs 7.5 lakh",
    statute := inCite y26 "Income-tax Act s. 17 (2) (vii) (the aggregate employer contribution above Rs 7,50,000 in a year is a perquisite)"
      "Income-tax Act, 2025 s. 17 (1) (h) (the aggregate employer contribution to a recognised provident fund, the scheme of s. 124 (1) and an approved superannuation fund in excess of ₹ 750000 in a tax year is a perquisite)",
    taxable := fun a _ => pos (TaxKernel.K.«employerPensionContribution».int a - 750000), acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Motor car provided by the employer (perquisite)",
    statute := inCite y26 "Income-tax Act s. 17 (2) (iii); Income-tax Rules, 1962 rule 3 (2), Table II Sl. No. (1) (c) (i) (car used partly for official and partly for private purposes, expenses met by the employer: Rs 1,800 a month up to 1.6 litres, Rs 2,400 above)"
      "Income-tax Act, 2025 s. 17 (1) (c); Income-tax Rules, 2026 rule 15 (3) (a), Table II Sl. No. (1) (c) (i) (from 1 April 2026: ₹ 5,000 a month up to 1.6 litres or electric vehicle, ₹ 7,000 above)",
    taxable := fun a _ =>
      if y26 then
        -- Act2025 s17(1)(c); Rules2026 r15(3)(a), TableII1(c)(i):
        -- "value of perquisite by way of use of motor car to an employee by an employer".
        -- This input represents an absent car by a nonpositive list price; field presence
        -- alone is not provision or use of a vehicle. Positive price activates valuation,
        -- whose amount still depends on engine/fuel, not on the purchase price.
        -- G.S.R.198(E),20March2026,effective1April2026,official PDF pp10-11:
        -- https://www.incometax.gov.in/iec/foportal/sites/default/files/2026-03/En-Notified-IT-Rules-2026-20-03-2026.pdf
        -- SHA25630bc85bf9d3ff23f378d5ddd2ca1d2e3d223134471fc8163aa5e2feecacb7e51.
        if TaxKernel.K.«companyCarListPrice».int a ≤ 0 then 0
        else if TaxKernel.K.«carFuelType».str a == "electric" || TaxKernel.K.«companyCarEngineCc».int a ≤ 1600 then 60000 else 84000
      else
        -- Income-tax Act 1961 s.17(2)(iii); Income-tax Rules 1962 r.3(2), Table II Sl. No. (1)(c)(i) (FY2025-26,
        -- national India); CBDT Notified ITR-3 AY2026-27 G.S.R. 228(E), 30 March 2026, Schedule S 1b
        -- "Value of perquisites as per section 17(2)"
        -- (https://www.incometax.gov.in/iec/foportal/sites/default/files/2026-04/Notification_No_47_2026.pdf,
        -- SHA256 25ef127233492a8821e20c8e9b1cb9ef95a879ecbf2b2b367cb7bf2681064d48).
        -- Nonpositive list price represents absence of an employer-provided motor car (no perquisite);
        -- conditions: employer-provided mixed-use motor car with employer-met expenses (input flag: listPrice > 0),
        -- engine cubic capacity <= 1600cc vs > 1600cc (input flag), no chauffeur (not modelled).
        if TaxKernel.K.«companyCarListPrice».int a ≤ 0 then 0
        else if TaxKernel.K.«companyCarEngineCc».int a > 1600 then 28800 else 21600,
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Specified security allotted by the employer (perquisite)",
    statute := inCite y26 "Income-tax Act s. 17 (2) (vi) (fair market value on exercise less the amount paid)"
      "Income-tax Act, 2025 s. 17 (1) (d) (value of any specified security or sweat equity shares allotted or transferred by the employer, free or at concessional rate)",
    taxable := fun a _ => TaxKernel.K.«employeeShareBenefit».int a, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Agricultural income (exempt; rate integration)",
    statute := inCite y26 "Income-tax Act s. 10 (1) (agricultural income exempt), s. 2 (1A); Finance Act s. 2 (agricultural income counted for the rate)"
      "Income-tax Act, 2025 s. 11 with Schedule II Sl. No. 1 (agricultural income not included in total income), s. 2 (5) (definition); Finance Act s. 2 (net agricultural income counted for the rate)",
    taxable := fun a _ => TaxKernel.K.«farmIncome».int a, acts := [.alias TaxKernel.K.«agriculturalIncome»] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Business income (presumptive or actual)",
    statute := inCite y26 "Income-tax Act s. 44AD (8 % of turnover up to Rs 2 crore), s. 44ADA (50 % of gross receipts of a profession up to Rs 50 lakh); ss. 28-37 otherwise"
      "Income-tax Act, 2025 s. 58 Table Sl. No. 1 (eligible business: 8 % of turnover, 6 % of receipts by banking or online modes, up to two crore rupees), Sl. No. 3 (specified profession: 50 % of gross receipts up to fifty lakh rupees); ss. 26-54 otherwise",
    taxable := fun a _ =>
      let r := TaxKernel.K.«businessRevenue».int a
      let prof := TaxKernel.K.«businessActivity».str a == "profession"
      if TaxKernel.K.«simplifiedRegime».bool a && prof && r ≤ 5000000 then bp r 5000
      else if TaxKernel.K.«simplifiedRegime».bool a && !prof && r ≤ 20000000 then bp r 800
      else pos (r - TaxKernel.K.«businessCosts».int a),
    acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«homeLoanInterest», who := .household, name := "Interest on a loan for a self-occupied house",
    statute := inCite y26 "Income-tax Act s. 24 (b) (Rs 2,00,000 for a self-occupied house) not allowed under the default regime of s. 115BAC (2)"
      "Income-tax Act, 2025 s. 22 (1) (b), (2) (a) (interest on borrowed capital for a property of s. 21 (6), within ₹ 200000) not allowed under the new tax regime of s. 202 (2) (a) (v)",
    taxable := fun h _ => TaxKernel.K.«homeLoanInterest».int h, acts := [] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Income of a minor child included with the parent",
    statute := inCite y26 "Income-tax Act s. 64 (1A) (income of a minor child clubbed with the parent's income); s. 10 (32) Rs 1,500 exemption disallowed under the default regime of s. 115BAC (2) (i)"
      "Income-tax Act, 2025 s. 99 (1) (c), (5) (b) (income of a minor child included in the parent's total income); Schedule III Sl. No. 17 ₹ 1,500 exclusion disallowed under the default regime of s. 202 (2) (a) (i)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then pos (TaxKernel.K.«childInvestmentIncome».int c) else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  -- model review (2 Dec 2026): Income-tax Act, 2025 s. 99 (1) (c), (5) (b) (1961 Act s. 64 (1A)): the same inclusion when the
  -- minor's passive income is stated under the ordinary income keys on the child (before: not read at all).
  { key := TaxKernel.K.«interest», who := .child, name := "Interest of a minor child included with the parent",
    statute := inCite y26 "Income-tax Act s. 64 (1A) (income of a minor child clubbed with the parent's income); s. 10 (32) Rs 1,500 exemption disallowed under the default regime of s. 115BAC (2) (i)"
      "Income-tax Act, 2025 s. 99 (1) (c), (5) (b) (income of a minor child included in the parent's total income); Schedule III Sl. No. 17 ₹ 1,500 exclusion disallowed under the default regime of s. 202 (2) (a) (i)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then pos (TaxKernel.K.«interest».int c) else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := TaxKernel.K.«dividends», who := .child, name := "Dividends of a minor child included with the parent",
    statute := inCite y26 "Income-tax Act s. 64 (1A) (income of a minor child clubbed with the parent's income); s. 10 (32) Rs 1,500 exemption disallowed under the default regime of s. 115BAC (2) (i)"
      "Income-tax Act, 2025 s. 99 (1) (c), (5) (b) (income of a minor child included in the parent's total income); Schedule III Sl. No. 17 ₹ 1,500 exclusion disallowed under the default regime of s. 202 (2) (a) (i)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then pos (TaxKernel.K.«dividends».int c) else 0, acts := [.add TaxKernel.K.«dividends» .pit] },
  { key := TaxKernel.K.«unearnedIncome», who := .child, name := "Passive income of a minor child included with the parent",
    statute := inCite y26 "Income-tax Act s. 64 (1A) (income of a minor child clubbed with the parent's income); s. 10 (32) Rs 1,500 exemption disallowed under the default regime of s. 115BAC (2) (i)"
      "Income-tax Act, 2025 s. 99 (1) (c), (5) (b) (income of a minor child included in the parent's total income); Schedule III Sl. No. 17 ₹ 1,500 exclusion disallowed under the default regime of s. 202 (2) (a) (i)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then pos (TaxKernel.K.«unearnedIncome».int c) else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own income from work",
    statute := inCite y26 "Income-tax Act s. 64 (1A) proviso (income from manual work or from skill, talent or specialised knowledge is not clubbed)"
      "Income-tax Act, 2025 s. 99 (1) (c) (i)-(ii) (income on account of work done by the child, or from activities applying the child's skill, talent, specialised knowledge or experience, is not included)",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Accommodation provided by the employer (perquisite)",
    statute := inCite y26 "Income-tax Act s. 17 (2) (i)-(ii); Income-tax Rules, 1962 rule 3 (1), Table I Sl. No. (2) (10 % of salary in cities over 40 lakh population, or the lease rental paid by the employer if lower)"
      "Income-tax Act, 2025 s. 17 (1) (a)-(b); Income-tax Rules, 2026 rule 15 (2) Table I Sl. No. (2) (b), column C (unfurnished leased accommodation: actual lease rental or 10 % of salary, whichever is lower); rule 15 (8) (k) (ordinary periodic employer pension included in monetary salary)",
    taxable := fun a _ =>
      -- Rule 15(8)(k): "any monetary payment, by whatever name called, from one or more employers".
      -- Ordinary pension is salary here (InTax.PersonIn); the distinct retirementLumpSum is not included.
      -- Rule 15(8)(k)(vi) excludes "commutation of pension and similar payments".
      -- Rule 15(2) Table I(2)(b), C: "lease rental ... or 10% of salary ... whichever is lower".
      -- G.S.R. 198(E), 20 March 2026, effective 1 April 2026, official PDF pp.9,16:
      -- https://www.incometax.gov.in/iec/foportal/sites/default/files/2026-03/En-Notified-IT-Rules-2026-20-03-2026.pdf
      -- SHA256 30bc85bf9d3ff23f378d5ddd2ca1d2e3d223134471fc8163aa5e2feecacb7e51.
      let salary := TaxKernel.K.«wages».int a + (if y26 then pos (TaxKernel.K.«pension».int a) else 0)
      min (TaxKernel.K.«employerHousingValue».int a) (bp salary 1000), acts := [.add TaxKernel.K.«wages» .pit] } ]

def rules25 : List Rule := inRules false
def rules26 : List Rule := inRules true

def inDisp (y26 : Bool) : List DispRule := [
  { key := TaxKernel.K.«acquiredBy», name := "Cost of a capital asset received by gift or inheritance",
    statute := inCite y26 "Income-tax Act s. 49 (1) (ii)-(iii) (cost to the previous owner), s. 2 (42A) Explanation 1 (b) (holding period includes the previous owner's)"
      "Income-tax Act, 2025 s. 73 (1) Table Sl. No. 1 (asset received under a gift or will, or by succession, inheritance or devolution: the previous owner's cost), s. 2 (101) (c) (B) (I) (holding period includes the previous owner's)",
    rw := basisRw false false false } ]

def disp25 : List DispRule := inDisp false
def disp26 : List DispRule := inDisp true

end InGlobal.HouseholdConcepts

namespace InGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m
def outer (d : DatedModel) : DatedModel := outerDated rules25 rules26 disp25 disp26 d

end InGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : InGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : InGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : InGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : InGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : InGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : InGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard InGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard InGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (InGlobal.HouseholdConcepts.arr (InGlobal.HouseholdConcepts.hhJ (InGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (InGlobal.HouseholdConcepts.num a "selfEmployment", InGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (InGlobal.HouseholdConcepts.arr (InGlobal.HouseholdConcepts.hhJ (InGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (InGlobal.HouseholdConcepts.num a "selfEmployment", InGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (InGlobal.HouseholdConcepts.arr (InGlobal.HouseholdConcepts.hhJ (InGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (InGlobal.HouseholdConcepts.num a "selfEmployment", InGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end
