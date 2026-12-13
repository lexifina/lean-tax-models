import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import MxTax.Household
import MxGlobal.Y2026.Pit.Household
import MxGlobal.Social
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

namespace MxGlobal.HouseholdConcepts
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
  | imss
  deriving BEq, Inhabited

def Heads.sel : Heads → Charge → Bool
  | .pit, c => c.oecd == .pit
  | .income, c => c.oecd == .pit || c.oecd == .incomeOther || c.oecd == .sscEmployee || c.oecd == .sscEmployer
      || c.oecd == .sscSelf || c.oecd == .payroll
  | .every, _ => true
  | .ssc, c => c.oecd == .sscEmployee || c.oecd == .sscEmployer || c.oecd == .sscSelf || c.oecd == .payroll
  | .imss, c => c.oecd == .sscEmployee || c.oecd == .sscEmployer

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
    | (some e, c) => if has e r.key then (let (e', c') := r.rw e; (e', c + c')) else (some e, c)
    | (none, c) => (none, c)) (some d, 0)

def runDisp (m : GlobalModel) (args : List String) (ds : List DispRule) (st : St) : St :=
  let g := st.g
  let xs := dispOf g
  let used := ds.filter (fun r => xs.any (fun d => has d r.key))
  if used.isEmpty then st else
  let rs := xs.map (dispOne ds)
  let ys := rs.filterMap (·.1)
  let chr := isum (rs.map (·.2))
  let g1 := { g with disposals := ys.map parseDisposal, raw := g.raw.setObjVal! TaxKernel.K.«disposals».name (Json.arr ys.toArray) }
  let g' := if chr == 0 then g1 else withHh g1 (TaxKernel.K.«charitable».addInt (hhJ g1) chr)
  { g := g', out := st.out ++ delta m args g g' .every (String.intercalate ", " (used.map (·.name)))
      (String.intercalate "; " (used.map (·.statute))) 0 }

/-- LISR arts. 93 XXIII(c), 130(I), 131 and 152: «Los demás donativos», valued by an authorized
appraisal and aggregated by recipient over the calendar year. This path covers explicit unrelated
or specified collateral gifts to Mexican residents, without acquisition expenses or provisional
payment credits. Spouse, lineal, unknown-relation and nonresident cases are not routed here. -/
def ordinaryGifts (g : CanonGlobal) : List (Nat × Int) :=
  if (g.year != 2025 && g.year != 2026) || TaxKernel.K.«nonResident».bool g.raw || TaxKernel.K.«nonResident».bool (hhJ g) then [] else
  ((TaxKernel.K.«transfers».arr g.raw).toList).filterMap fun transfer => do
    if TaxKernel.K.«kind».str transfer != "gift" || !["unrelated", "sibling", "nieceNephew"].contains (TaxKernel.K.«relation».str transfer) then
      none else
    let recipient ← (transfer.getObjValAs? Nat "person").toOption
    let assessed ← (transfer.getObjValAs? Int "assessed").toOption
    if assessed > 0 then some (recipient, assessed * 100) else none

def giftChargesFor (recipients : List α) (general : α → Bool) (assess : α → Int → Int → Int)
    (gifts : List (Nat × Int)) (exempt : Int) : List Charge :=
  recipients.zipIdx.filterMap fun (recipient, idx) =>
    let gross := isum ((gifts.filter (·.1 == idx)).map (·.2))
    -- 2 Dec 2026: LISR art. 130 fr. I ("Se consideran ingresos por adquisición de bienes:
    -- I. La donación.") is Título IV Cap. V income of every individual; the RESICO option of art. 113-E covers only
    -- business, professional and rental income, so the recipient's regime does not remove the charge.
    if gross == 0 || (general recipient && false) then none else
    let taxable := pos (gross - exempt)
    let due := assess recipient gross taxable - assess recipient 0 0
    if due == 0 then none else
    some (flatCharge .pit "ISR por adquisición de bienes" due (base := taxable / 100)
      (statute := "LISR arts. 93 XXIII(c), 130(I), 131 y 152; decreto DOF 27-01-2016, tercero transitorio"))

def giftCharges (g : CanonGlobal) (gifts : List (Nat × Int)) : List Charge :=
  if gifts.isEmpty then [] else
  let exempt := 3 * (MxTax26.mxYearAll g.year).umaAnnual
  if g.year == 2026 then
    giftChargesFor (MxTax26.personsOf g.household) (·.regime == .general) (fun person gross taxable =>
      (MxTax26.personTax { person with acquisitionGross := gross, acquisitionTaxable := taxable }).isrPesos) gifts exempt
  else
    giftChargesFor (MxTax.personsOf g.household) (·.regime == .general) (fun person gross taxable =>
      (MxTax.personTax { person with acquisitionGross := gross, acquisitionTaxable := taxable }).isrPesos) gifts exempt

def present (rs : List Rule) (ds : List DispRule) (g : CanonGlobal) : Bool :=
  let h := hhJ g
  rs.any (fun r => (people r h).any (fun (_, p) => has p r.key)) || ds.any (fun r => (dispOf g).any (fun d => has d r.key)) ||
    !(ordinaryGifts g).isEmpty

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
  let st := if st.pool.isEmpty then st else runPool m args (hhJ g) st
  st.out ++ giftCharges st.g (ordinaryGifts g)

def family (m : GlobalModel) (rs : List Rule) (ds : List DispRule) : Family :=
  { name := "household concepts (optional inputs)", covers := [],
    run := fun args g _ => if g.entity == .company || !present rs ds g then [] else runAll m rs ds args g }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A line without the concept keys: the family books nothing. -/
theorem family_none (m : GlobalModel) (rs : List Rule) (ds : List DispRule) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : present rs ds g = false) : (family m rs ds).run args g prev = [] := by
  simp [family, h]

/-- LSS arts. 27–30, 36, 107 and 211: `adults[].mxImssEquitySbcPesos` declares the additional
annual integrated contribution salary in pesos from shares actually delivered for work
(«prestaciones en especie y cualquiera otra cantidad o prestación que se entregue al trabajador
por su trabajo»). Use only for ordinary full-year insured employment, cash daily wage above the
applicable local minimum, and uniform contribution salary after art. 30 integration, net of art. 27
exclusions and not already included in wages. The PIT option spread and local payroll outlay do not
declare these facts. The existing calendar and cap apply; pension and minimum-wage cases are outside
this adjustment. -/
def imssEquityFamily (m : GlobalModel) : Family :=
  { name := "IMSS remuneración integrada en especie", covers := [],
    run := fun args g _ =>
      if g.entity == .company || (g.year != 2025 && g.year != 2026) then [] else
      let household := hhJ g
      let minimum := (MxTax26.mxYearAll g.year).salMin
      ((TaxKernel.K.«adults».arr household).toList).zipIdx.flatMap fun (adult, idx) =>
        let addition := TaxKernel.K.«mxImssEquitySbcPesos».int adult
        if addition ≤ 0 || TaxKernel.K.«wages».int adult * 100 ≤ minimum * 365 || TaxKernel.K.«pension».int adult != 0 ||
            TaxKernel.K.«mxAsimilado».bool adult then [] else
        let adjusted := withHh g (addTo household idx "wages" addition)
        let charges := delta m args g adjusted .imss "IMSS remuneración integrada en especie" "LSS arts. 27–30, 36, 107 y 211" addition
        if MxGlobal.Social.declaredMonthlyImssCdmx g.year adult then
          charges.filter (fun charge => charge.oecd == .sscEmployee)
        else charges }

/-- LISR art. 94 fr. VII, LSS art. 27 (Cámara de Diputados DOF 07-06-2024 and 15-01-2026), and
Código Fiscal de la Ciudad de México arts. 156 and 158 (SCJN consolidations 01-01-2025 and
09-10-2026): employer-granted share benefits (`employeeShareBenefit`) are remuneration for
subordinate personal work («prestaciones en especie y cualquiera otra cantidad o prestación
que se entregue al trabajador por su trabajo»; «erogaciones en dinero o en especie por concepto
de remuneración al trabajo personal subordinado») and enter the wage, IMSS contribution-salary
(SBC), and CDMX payroll-tax bases before the tax model runs. -/
def integrateShareBenefit (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company then g else
  let h := hhJ g
  let adults := (TaxKernel.K.«adults».arr h).toList
  if !adults.any (fun a => TaxKernel.K.«employeeShareBenefit».int a > 0) then g else
  let adults' := adults.map fun a =>
    let b := pos (TaxKernel.K.«employeeShareBenefit».int a)
    if b == 0 then a else TaxKernel.K.«employeeShareBenefit».setInt (addI a TaxKernel.K.«wages».name b) 0
  withHh g (h.setObjVal! TaxKernel.K.«adults».name (Json.arr adults'.toArray))

def preTransform (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g => m.route (integrateShareBenefit g),
    families := m.families.map fun f =>
      { f with run := fun args g prev => f.run args (integrateShareBenefit g) prev },
    unsupported := fun args g => m.unsupported args (integrateShareBenefit g) }

def wrap (rs : List Rule) (ds : List DispRule) (m : GlobalModel) : GlobalModel :=
  let m' := preTransform m
  if rs.isEmpty && ds.isEmpty then m' else
  { m' with families := m'.families ++ [
      { family m' rs ds with run := fun args g prev => (family m' rs ds).run args (integrateShareBenefit g) prev },
      { imssEquityFamily m' with run := fun args g prev => (imssEquityFamily m').run args (integrateShareBenefit g) prev } ] }

/-- The model of each year with its year's rules (2025 rules before 2026). -/
def wrapDated (r25 r26 : List Rule) (d25 d26 : List DispRule) (d : DatedModel) : DatedModel :=
  { base := wrap r25 d25 d.base,
    years := d.years.map (fun m => if (m.year) ≥ 2026 then wrap r26 d26 m else wrap r25 d25 m) }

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

end MxGlobal.HouseholdConcepts

namespace MxGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Mexico (Ley del Impuesto sobre la Renta; diputados.gob.mx). UMA 2025: 113.14 diaria, 41 273.52 anual; UMA 2026 (desde el 1 de febrero): 117.31 diaria, 42 794.64 anual (INEGI, DOF 9/1/2026). -/


/-- LISR art. 113-F: tasa sobre el total de los ingresos anuales del RESICO. -/
def resicoRate (r : Int) : Int :=
  if r ≤ 300000 then 100 else if r ≤ 600000 then 110 else if r ≤ 1000000 then 150 else if r ≤ 2500000 then 200 else 250

def resico (a : Json) : Bool := TaxKernel.K.«simplifiedRegime».bool a && TaxKernel.K.«businessRevenue».int a ≤ 3500000

def mxRules (umaC umaA : Int) : List Rule := [
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "ISR sobre retiro en una sola exhibición",
    statute := "LISR art. 93 fr. XIII (exentos hasta 90 veces la UMA por cada año de cotización), art. 95",
    taxable := fun a _ => pos (TaxKernel.K.«retirementLumpSum».int a - 90 * umaC * TaxKernel.K.«serviceYears».int a / 100), acts := [.add TaxKernel.K.«pension» .pit] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "ISR sobre indemnización por separación",
    statute := "LISR art. 93 fr. XIII (exentos hasta 90 veces la UMA por cada año de servicio), art. 95 (tasa del último sueldo)",
    taxable := fun a _ => pos (TaxKernel.K.«terminationPayment».int a - 90 * umaC * TaxKernel.K.«serviceYears».int a / 100), acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "ISR sobre ingresos de actividades agrícolas, ganaderas, silvícolas o pesqueras",
    statute := "LISR art. 74 párrafos 11 y 12 (personas físicas: exentos hasta 40 UMA anuales; reducción del 40 % del impuesto hasta 423 UMA)",
    taxable := fun a _ => let x := TaxKernel.K.«farmIncome».int a;
      bp (min (pos (x - 40 * umaA)) (383 * umaA)) 6000 + pos (x - 423 * umaA),
    acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "ISR de actividades empresariales y profesionales (régimen general)",
    statute := "LISR art. 100, 109 (ingresos menos deducciones autorizadas)",
    taxable := fun a _ => if resico a then 0 else pos (TaxKernel.K.«businessRevenue».int a - TaxKernel.K.«businessCosts».int a),
    acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "ISR del Régimen Simplificado de Confianza",
    statute := "LISR art. 113-E (ingresos hasta 3 500 000 pesos), art. 113-F (1 %, 1.1 %, 1.5 %, 2 % o 2.5 % del total de los ingresos)",
    taxable := fun a _ => if resico a then bp (TaxKernel.K.«businessRevenue».int a) (resicoRate (TaxKernel.K.«businessRevenue».int a)) else 0,
    acts := [.flat "ISR RESICO" 10000] },
  { key := TaxKernel.K.«tuitionPaid», who := .household, name := "Deducción de colegiaturas",
    statute := "Decreto de estímulos fiscales DOF 26/12/2013 art. 1.8 (colegiaturas: límite anual de 24 500 pesos por alumno de bachillerato, menor en otros niveles); en el cálculo anual (LISR art. 152)",
    taxable := fun h _ => min (TaxKernel.K.«tuitionPaid».int h) (24500 * max 1 ((TaxKernel.K.«children».arr h).toList).length), acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "interest", "incomes:interest", "rentalIncome*6500", "incomes:rent*6500"] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "ISR del hijo sobre intereses (contribuyente propio)",
    statute := "LISR art. 1 (personas físicas residentes), art. 133-134 (intereses)",
    taxable := fun c _ => TaxKernel.K.«childInvestmentIncome».int c, acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "ISR del hijo sobre salarios",
    statute := "LISR art. 1, art. 94",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] } ]

def rules25 : List Rule := mxRules 11314 41274
def rules26 : List Rule := mxRules 11731 42795

def disp25 : List DispRule := [
  { key := TaxKernel.K.«buyerConnected», name := "Operación con parte relacionada",
    statute := "LISR art. 90 penúltimo párrafo (las personas físicas que realicen operaciones con partes relacionadas consideran los precios que hubieran utilizado partes independientes)",
    rw := connectedRw 0 false },
  { key := TaxKernel.K.«acquiredBy», name := "Costo de bienes adquiridos por herencia, legado o donación",
    statute := "LISR art. 124 último párrafo (se considera el costo que pagó el autor de la sucesión o el donante)",
    rw := basisRw false false false } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard resicoRate 700000 == 150

end MxGlobal.HouseholdConcepts

namespace MxGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m

end MxGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : MxGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : MxGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : MxGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : MxGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : MxGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : MxGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard MxGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard MxGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (MxGlobal.HouseholdConcepts.arr (MxGlobal.HouseholdConcepts.hhJ (MxGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (MxGlobal.HouseholdConcepts.num a "selfEmployment", MxGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (MxGlobal.HouseholdConcepts.arr (MxGlobal.HouseholdConcepts.hhJ (MxGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (MxGlobal.HouseholdConcepts.num a "selfEmployment", MxGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (MxGlobal.HouseholdConcepts.arr (MxGlobal.HouseholdConcepts.hhJ (MxGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (MxGlobal.HouseholdConcepts.num a "selfEmployment", MxGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end
