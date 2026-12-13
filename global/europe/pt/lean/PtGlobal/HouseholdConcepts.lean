import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import PtGlobal.HomeLoan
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

namespace PtGlobal.HouseholdConcepts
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

/-- L057 (reviewer D5 2026-12-12): detail entries of the Portuguese PIT model (`detail` of its output) a rule can defer
to. -/
inductive PitDetail where
  | homeLoanInterestDeduction
  deriving Repr, Inhabited, DecidableEq
def PitDetail.key : PitDetail → String
  | .homeLoanInterestDeduction => "homeLoanInterestDeduction_cents"

/-- L058/L057 (reviewer D5 2026-12-12, as D4 for the other copies): a rule's `key` and an act's `field` / `key` are declared
input keys (`TaxKernel.K`), not Strings: a misspelt or undeclared name no longer compiles. Where the JSON name is needed
it is `InputKey.name`, read through this coercion. -/
local instance : Coe TaxKernel.InputKey String := ⟨TaxKernel.InputKey.name⟩

/-- the PT 1.x model's household-unit field (written by the act); declared here (`registered := false`) -/
def pt_unitKey : TaxKernel.InputKey := ⟨"pt_unit", .amount, "as the 1.x model reads it", .zero, false⟩

structure Rule where
  key : TaxKernel.InputKey
  who : Who
  name : String
  statute : String
  /-- the part the acts apply to, from the person's (household's, child's) object; the household object second -/
  taxable : Json → Json → Int
  acts : List Act
  /-- L057 (reviewer D5 2026-12-12): the PIT's own detail entry that already gives this relief (the rule then adds
  nothing); a closed list of the PIT model's detail keys (was the key as a String) -/
  nativePitDetail : Option PitDetail := none
  /-- above 0: a `credit` of this rule is also limited to this share (bp) of the art. 68 coleta of the model's own
  return (`coletaArt68_cents`), as EBF art. 63.º n.º 1 c) limits donations -/
  coletaCapBp : Int := 0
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

def terminationAssessment (adult : Json) : Int × Bool :=
  let award := pos (TaxKernel.K.«terminationPayment».int adult)
  let ordinary := min award (pos (TaxKernel.K.«terminationOrdinaryTaxablePortion».int adult))
  if ordinary == award || TaxKernel.K.«terminationNewLinkWithin24Months».bool adult || TaxKernel.K.«terminationReliefInPrior5Years».bool adult then
    (award, false)
  else
    match (adult.getObjValD TaxKernel.K.«terminationPrior12MonthAverage».name).getInt?.toOption,
          (adult.getObjValD TaxKernel.K.«serviceYears».name).getInt?.toOption with
    | some average, some years =>
      if average ≥ 0 && years > 0 then (max ordinary (award - average * years), false) else (ordinary, true)
    | _, _ => (ordinary, true)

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

def adultFields : List String :=
  ["wages", "selfEmployment", "pension", "age", "pt_accountingProfit", "pt_otherServiceReceipts", "pt_taxableShareDiscount", "pt_taxableCarBenefit"]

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
    let c0 := if r.coletaCapBp ≤ 0 then c0 else
      min c0 (bp (num ((m.pit args g.household).getObjValD TaxKernel.K.«detail».name) "coletaArt68_cents") r.coletaCapBp / 100)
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
    if x == 0 || (match r.nativePitDetail with | some d => has ((m.pit args st.g.household).getObjValD TaxKernel.K.«detail».name) d.key | none => false) then st
    else r.acts.foldl (runAct m args r i p x) st) st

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

def terminationNotes (g : CanonGlobal) : List String :=
  if g.entity != .company && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun adult => (terminationAssessment adult).2) then
    ["CIRS art. 2.º(4)(b): compensação por cessação parcialmente indeterminada sem remuneração média regular tributável dos últimos 12 meses e antiguidade aplicável; apenas a parte certa foi considerada."]
  else []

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

end PtGlobal.HouseholdConcepts

namespace PtGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Portugal (Código do IRS; info.portaldasfinancas.gov.pt) -/

/-- CIRS art.28(2),(3),(6): prior-period eligibility and cessation effective in the following period. -/
def ptSimpl (a : Json) : Bool :=
  if TaxKernel.K.«businessAccountingElected».bool a then false else
  let prior := if TaxKernel.K.«priorYearBusinessRevenue».has a then TaxKernel.K.«priorYearBusinessRevenue».int a else TaxKernel.K.«businessRevenue».int a
  let earlier := TaxKernel.K.«secondPriorYearBusinessRevenue».int a
  if TaxKernel.K.«priorYearBusinessRegime».str a == "entry" then prior ≤ 200000
  else !(prior > 250000 || (prior > 200000 && earlier > 200000))

def ptListedProfession (adult : Json) : Bool :=
  ptSimpl adult && TaxKernel.K.«businessActivity».str adult == "profession"

def ptCoeff (a : Json) : Int :=
  if TaxKernel.K.«businessActivity».str a == "goods" then 1500 else if TaxKernel.K.«businessActivity».str a == "profession" then 7500 else 3500

def ptDep (rmmg14 : Int) (c : Json) (inc : Int) : Bool :=
  let age := TaxKernel.K.«age».int c
  age < 18 || (age ≤ 25 && inc ≤ rmmg14)

def ptRules (rmmg14 : Int) : List Rule := [
  { key := TaxKernel.K.«assessmentUnit», who := .household, name := "IRS: tributação separada ou conjunta do casal",
    statute := "CIRS art. 13.º n.º 2 e art. 59.º n.º 1 (casados ou unidos de facto são tributados separadamente, salvo opção pela tributação conjunta), art. 69.º (quociente conjugal: o rendimento coletável conjunto dividido por 2)",
    taxable := fun h _ => if TaxKernel.K.«assessmentUnit».str h == "joint" || TaxKernel.K.«assessmentUnit».str h == "separate" then 1 else 0,
    acts := [.copy pt_unitKey] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Ganhos de planos de opções e de ações",
    statute := "CIRS art. 2.º n.º 3 b) 7) e art. 24.º n.º 4 (ganhos derivados de planos de opções, de subscrição ou de atribuição sobre valores mobiliários são rendimentos da categoria A)",
    taxable := fun a _ => TaxKernel.K.«employeeShareBenefit».int a, acts := [.add TaxKernel.K.«pt_taxableShareDiscount» .pit] }, -- CRC art. 48.º j); CIRS art. 25.º n.º 2.
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "IRS: compensação por cessação do contrato acima do limite",
    statute := "CIRS art. 2.º n.os 4–7: remuneração regular média tributável dos últimos 12 meses × antiguidade; direitos vencidos e remuneração de cargos abrangidos não beneficiam da exclusão; novo vínculo e benefício anterior nos prazos legais determinam tributação integral.",
    taxable := fun adult _ => (terminationAssessment adult).1, -- CIRS art. 2.º n.º 4 b): «auferidas nos últimos 12 meses».
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "IRS: viatura atribuída ao trabalhador",
    statute := "CIRS art. 2.º n.º 3 b) 9) e art. 24.º n.º 5; aproximação sem elementos separados da viatura",
    taxable := fun a _ => bp (TaxKernel.K.«companyCarListPrice».int a) 900, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Rendimentos empresariais e profissionais (regime simplificado ou contabilidade organizada)",
    statute := "CIRS art. 28.º (regime simplificado até 200 000 EUR), art. 31.º n.º 1 (coeficientes: 0,15 vendas, 0,75 atividades profissionais do art. 151.º, 0,35 outras prestações de serviços); art. 32.º (contabilidade organizada)",
    taxable := fun a _ => if ptSimpl a then bp (TaxKernel.K.«businessRevenue».int a) (ptCoeff a) else if TaxKernel.K.«businessCosts».has a then pos (TaxKernel.K.«businessRevenue».int a - TaxKernel.K.«businessCosts».int a) else 0,
    acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«homeLoanInterest», who := .household, name := "Dedução de juros de crédito à habitação própria e permanente",
    statute := "CIRS art. 78.º-E n.º 1 b) (15 % dos juros, até 296 EUR, contratos celebrados até 31 de dezembro de 2011)",
    taxable := fun h _ => PtGlobal.HomeLoan.eligibleInterest h, acts := [.credit "Dedução juros habitação" 1500 296 false],
    nativePitDetail := some .homeLoanInterestDeduction },
  { key := TaxKernel.K.«pensionContributions», who := .household, name := "Dedução de aplicações em planos de poupança-reforma",
    statute := "EBF art. 21.º n.º 2 (20 % dos valores aplicados em PPR por sujeito passivo, até 400 EUR com menos de 35 anos, 350 EUR dos 35 aos 50 anos, 300 EUR com mais de 50 anos); CIRS art. 78.º n.º 1 k)",
    -- the household amount is read as the first adult's applications; the limit of CIRS art. 78.º n.º 7 on the sum
    -- of the deductions is not applied
    taxable := fun h _ =>
      let age := num (((TaxKernel.K.«adults».arr h).toList).getD 0 Json.null) "age"
      let cap : Int := if age < 35 then 400 else if age ≤ 50 then 350 else 300
      min (pos (TaxKernel.K.«pensionContributions».int h)) (cap * 5),
    acts := [.credit "Dedução PPR" 2000 (-1) false] },
  -- EBF art. 21.º n.º 3 b) (text of the Autoridade Tributária, redação da Lei n.º 71/2018 and Lei n.º 31/2024): on a
  -- total or partial reimbursement "A matéria colectável é constituída por dois quintos do rendimento" and "A
  -- tributação é autónoma, sendo efectuada à taxa de 20 %": 8 % of the income part of the payout. The input is that
  -- income part (payout less the amounts applied), for a reimbursement within the conditions of the law; n.º 5
  -- (21,5 % outside them) and n.º 3 a) (regular payments, category H) are not read.
  { key := TaxKernel.K.«pprPayoutIncome», who := .household, name := "Reembolso de plano de poupança-reforma",
    statute := "EBF art. 21.º n.º 3 b) 1) e 2) (reembolso de PPR: matéria coletável de dois quintos do rendimento, tributação autónoma à taxa de 20 %)",
    taxable := fun h _ => pos (TaxKernel.K.«pprPayoutIncome».int h),
    acts := [.flat "Tributação autónoma do reembolso de PPR (8 % do rendimento)" 800] },
  { key := TaxKernel.K.«charitable», who := .household, name := "Dedução de donativos em dinheiro",
    statute := "EBF art. 63.º n.º 1 c) (25 % dos donativos em dinheiro a entidades do art. 62.º, até 15 % da coleta); CIRS art. 78.º n.º 1 k)",
    -- `charitable` is read as cash donations to entities other than the State (EBF art. 63.º n.º 1 a)-b): no limit there)
    taxable := fun h _ => pos (TaxKernel.K.«charitable».int h),
    acts := [.credit "Dedução donativos" 2500 (-1) false], coletaCapBp := 1500 },
  { key := TaxKernel.K.«tuitionPaid», who := .household, name := "Dedução de despesas de educação e formação",
    statute := "CIRS art. 78.º-D n.º 1 (30 % das despesas de formação e educação, até 800 EUR por agregado)",
    taxable := fun h _ => TaxKernel.K.«tuitionPaid».int h, acts := [.credit "Dedução despesas de educação" 3000 800 false] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Rendimentos do dependente menor no agregado familiar",
    statute := "CIRS art. 13.º n.º 4-6 (a tributação respeita ao agregado familiar, incluindo os dependentes menores)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then TaxKernel.K.«childInvestmentIncome».int c else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "IRS autónomo do filho maior sobre juros",
    statute := "CIRS art. 13.º n.º 1 e 6, art. 71.º n.º 1 a) (tributação autónoma do filho maior)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then 0 else TaxKernel.K.«childInvestmentIncome».int c, acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Rendimentos de trabalho do dependente no agregado familiar",
    statute := "CIRS art. 13.º n.º 4-5 (dependentes menores, ou até 25 anos com rendimentos anuais até ao valor da retribuição mínima mensal garantida anual, englobados no agregado)",
    taxable := fun c _ => let x := TaxKernel.K.«childEarnings».int c; if ptDep rmmg14 c x then x else 0, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "IRS e contribuições autónomos do filho não dependente",
    statute := "CIRS art. 13.º n.º 1 e 5 b) (filho maior que exceda o limite de rendimentos ou idade de dependente é tributado autonomamente)",
    taxable := fun c _ => let x := TaxKernel.K.«childEarnings».int c; if ptDep rmmg14 c x then 0 else x, acts := [.own TaxKernel.K.«wages»] } ]

/-- Retribuição mínima mensal garantida anual (14 meses): 870 × 14 = 12 180 EUR em 2025; 920 × 14 = 12 880 EUR em 2026 (DL 1/2025; DL 2026). -/
def rules25 : List Rule := ptRules 12180
def rules26 : List Rule := ptRules 12880

def disp25 : List DispRule := [
  { key := TaxKernel.K.«acquiredBy», name := "Valor de aquisição a título gratuito",
    statute := "CIRS art. 45.º n.º 1 e 3 (valor considerado para efeitos do imposto do selo ou o valor patrimonial tributário; até 2 anos antes da doação nas doações isentas)",
    rw := basisRw true true true } ]

def disp26 : List DispRule := disp25

end PtGlobal.HouseholdConcepts

namespace PtGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m
def outer (d : DatedModel) : DatedModel := outerDated rules25 rules26 disp25 disp26 d

end PtGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : PtGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : PtGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : PtGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : PtGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : PtGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : PtGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard PtGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard PtGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (PtGlobal.HouseholdConcepts.arr (PtGlobal.HouseholdConcepts.hhJ (PtGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (PtGlobal.HouseholdConcepts.num a "selfEmployment", PtGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (PtGlobal.HouseholdConcepts.arr (PtGlobal.HouseholdConcepts.hhJ (PtGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (PtGlobal.HouseholdConcepts.num a "selfEmployment", PtGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (PtGlobal.HouseholdConcepts.arr (PtGlobal.HouseholdConcepts.hhJ (PtGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (PtGlobal.HouseholdConcepts.num a "selfEmployment", PtGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end
