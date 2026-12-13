import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import CaGlobal.ChargeIds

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

namespace CaGlobal.HouseholdConcepts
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

def adultFields : List String := ["wages", "selfEmployment", "pension", "companyCarStandbyBenefit", "age"]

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

/-- Ontario province Taxation Act 2007 s.24(0.1),(2), 2025/2026:
"X" is the individual's taxable income, including the taxable option benefit.
Official https://www.ontario.ca/laws/statute/07t11, consolidation 2026-07-01,
held ca/law/on_07t11.txt, SHA256
37b032d8b3d213542f2fd530899249ba2decd27ebfca801e04618fd1c7754af0.
Keep the premium component named when the option alias books a combined PIT change;
reclassify that component without changing the total, even if the combined change is zero. -/
def ohpOf (m : GlobalModel) (args : List String) (g : CanonGlobal) : Int :=
  isum (((chargesOf m args g).filter fun c => c.oecd == .pit && c.isId CaGlobal.ChargeIds.ohp).map (·.due))

def hhCanonGlobal (c : HouseholdLine) : CanonGlobal :=
  { id := c.id, year := c.year, entity := .household, household := c, raw := c.raw }

def hasOptionAlias (r : Rule) : Bool :=
  r.who == .adult && r.acts.any (fun a => match a with | .alias k => k == TaxKernel.K.«stockOptionBenefit» | _ => false)

def withOptionAliasAdults (rs : List Rule) (c : HouseholdLine) (upTo : Option Nat := none) : Json :=
  let h0 := c.raw
  let optRules := rs.filter hasOptionAlias
  optRules.foldl (fun h r =>
    ((TaxKernel.K.«adults».arr h0).toList).zipIdx.foldl (fun h (p, i) =>
      let take := match upTo with | none => true | some k => i < k
      if !take || !has p r.key then h else
      let x := r.taxable p h0
      if x == 0 then h else mapIdx h "adults" i (fun a => TaxKernel.K.«stockOptionBenefit».addInt a x)) h) h0

def optionOhpPitDelta (m : GlobalModel) (args : List String) (rs : List Rule) (c : HouseholdLine) (adultIdx : Option Nat := none) : Int :=
  match adultIdx with
  | none =>
    let h1 := withOptionAliasAdults rs c none
    if h1 == c.raw then 0 else
    let g0 := hhCanonGlobal c
    ohpOf m args (withHh g0 h1) - ohpOf m args g0
  | some idx =>
    let h0 := withOptionAliasAdults rs c (some idx)
    let h1 := withOptionAliasAdults rs c (some (idx + 1))
    if h1 == h0 then 0 else
    let gBase := hhCanonGlobal c
    ohpOf m args (withHh gBase h1) - ohpOf m args (withHh gBase h0)

def optionHealthPremium (m : GlobalModel) (args : List String) (c0 : HouseholdLine) (r : Rule) (i : Nat)
    (g g' : CanonGlobal) (x : Int) (ds : List Charge) : List Charge :=
  let dPremium := ohpOf m args g' - ohpOf m args g
  let dPit := optionOhpPitDelta m args [r] c0 (some i)
  let remPremium := dPremium - dPit
  if dPremium == 0 && remPremium == 0 then ds else
    let central (c : Charge) := c.oecd == .pit && c.level == .central && c.bearer == .entity
    let ordinary := isum ((ds.filter central).map (·.due)) - dPremium
    (if ordinary == 0 then [] else [flatCharge .pit r.name ordinary
      (level := .central) (bearer := .entity) (statute := r.statute) (base := x)])
    ++ (ds.filter fun c => !central c)
    ++ (if remPremium == 0 then [] else [flatCharge .pit "OntarioHealthPremium" remPremium (chargeId := some CaGlobal.ChargeIds.ohp)
      (statute := "Ontario province: Taxation Act, 2007 s.24(0.1),(2); premium on taxable income including the taxable security-option benefit") (base := x)])

def runAct (m : GlobalModel) (args : List String) (c0 : HouseholdLine) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :=
  let g := st.g
  let h := hhJ g
  let ai := if r.who == .adult then i else 0
  match a with
  | .add field hd =>
    let g' := withHh g (if r.who == .child && adultFields.contains field then addTo h 0 field x else addTo h ai field x)
    let ds := delta m args g g' hd r.name r.statute x
    -- Ontario Taxation Act, 2007 s.24(0.1),(1),(2), Ontario province, 2025/2026:
    -- “X” is the individual's taxable income; above $72,000 and at most $200,000,
    -- the premium is $600 plus 25% of up to $600 above $72,000. Preserve this
    -- named premium when a non-cash s.6(2) automobile benefit enters that income.
    -- Official https://www.ontario.ca/laws/statute/07t11, consolidation 2026-07-01,
    -- held ca/law/on_07t11.json SHA256 45e0fd05eb21d2a984c40255e8cf61245c745f1b15db915757472673edb79cb1.
    let ds := if field == "companyCarStandbyBenefit" then
      let premium (gg : CanonGlobal) :=
        isum (((chargesOf m args gg).filter fun c => c.oecd == .pit && c.isId CaGlobal.ChargeIds.ohp).map (·.due))
      let dPremium := premium g' - premium g
      if dPremium == 0 then ds else
        let rest := ds.filterMap fun c =>
          if c.oecd == .pit && c.level == .central && c.bearer == .entity then
            let ordinary := c.due - dPremium
            if ordinary == 0 then none else some (flatCharge .pit r.name ordinary
              (level := .central) (bearer := .entity) (statute := r.statute) (base := x))
          else some c
        rest ++ [flatCharge .pit "OntarioHealthPremium" dPremium (chargeId := some CaGlobal.ChargeIds.ohp)
          (statute := "Ontario province: Taxation Act, 2007 s.24(0.1),(1),(2); premium on taxable income including an employer automobile standby benefit") (base := x)]
      else ds
    { st with g := g', out := st.out ++ ds }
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
    let ds := delta m args g g' .every r.name r.statute x
    -- Ontario s.24: preserve the named premium on the option's taxable-income change.
    let ds := if key == "stockOptionBenefit" then optionHealthPremium m args c0 r i g g' x ds else ds
    { st with g := g', out := st.out ++ ds }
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

def runRule (m : GlobalModel) (args : List String) (c0 : HouseholdLine) (h0 : Json) (st : St) (r : Rule) : St :=
  (people r h0).foldl (fun st (i, p) =>
    if !has p r.key then st else
    let x := r.taxable p h0
    if x == 0 then st else r.acts.foldl (runAct m args c0 r i p x) st) st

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
  let st := rs.foldl (runRule m args g.household (hhJ g)) st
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
    pit := fun args c =>
      let j := m.pit args c
      let dPit := optionOhpPitDelta m args rs c none
      if dPit == 0 then j else
      match j.getObjVal? TaxKernel.K.«surtaxes».name with
      | .ok (.obj _) =>
        let s := j.getObjValD TaxKernel.K.«surtaxes».name
        let cur := TaxKernel.K.«OntarioHealthPremium».int s
        j.setObjVal! TaxKernel.K.«surtaxes».name (s.setObjVal! TaxKernel.K.«OntarioHealthPremium».name (toJson (cur + dPit)))
      | _ => j
    families := m.families ++ [family m rs ds] }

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
  key : TaxKernel.InputKey  -- L058/L057 (reviewer D4): a declared key, was a String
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

end CaGlobal.HouseholdConcepts

namespace CaGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Canada (Income Tax Act, R.S.C. 1985 c. 1 (5th Supp.); laws-lois.justice.gc.ca) -/

def inCite (y26 : Bool) (a b : String) : String := if y26 then b else a

def caRules (y26 : Bool) : List Rule := [
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Business income",
    statute := "ITA ss. 9 (income from a business is its profit), 18 (1) (a); CPP Act s. 13 (self-employed earnings)",
    taxable := fun a _ => let r := TaxKernel.K.«businessRevenue».int a; pos (r - TaxKernel.K.«businessCosts».int a), acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Retiring allowance",
    statute := "ITA ss. 56 (1) (a) (ii), 248 (1) retiring allowance (included in income; not pensionable or insurable earnings)",
    taxable := fun a _ => TaxKernel.K.«terminationPayment».int a, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "RRSP withdrawal",
    statute := "ITA s. 146 (8) (amounts received out of an RRSP are income)",
    taxable := fun a _ => TaxKernel.K.«retirementLumpSum».int a, acts := [.alias TaxKernel.K.«rrspWithdrawal»] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Employer contributions to a registered pension plan",
    statute := "ITA s. 6 (1) (a) (i) (employer contributions to a registered pension plan are not a taxable benefit)",
    taxable := fun a _ => TaxKernel.K.«employerPensionContribution».int a, acts := [] },
  -- ITA s. 6(2): "A/B × [2% × (C × D) + 2/3 × (E - F)]"; available months and personal-use distance are not input.
  -- ITA s. 122.7(1),(2): employment income is working income; an eligible claimant is "deemed to have paid" the refundable benefit on account of tax.
  -- EI SOR/97-33 s. 2(3)(a): "any non-cash benefit, other than ... board or lodging" is excluded from insurable earnings.
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Standby charge for an employer-provided automobile",
    statute := "ITA ss. 6(1)(e), 6(2) (standby charge); CPP Act s. 12 (pensionable employment income); EI SOR/97-33 s. 2(3)(a) (non-cash benefit excluded); ITA s. 122.7(1),(2) (working income; refundable deemed payment)",
    taxable := fun a _ => bp (TaxKernel.K.«companyCarListPrice».int a) 2400, acts := [.add TaxKernel.K.«companyCarStandbyBenefit» .income] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Employee stock option benefit",
    statute := "ITA s. 7 (1) (a) (benefit on exercise), s. 110 (1) (d) (one-half deduction when the price was not below fair market value), s. 7 (1.1) (CCPC shares)",
    taxable := fun a _ => TaxKernel.K.«employeeShareBenefit».int a, acts := [.alias TaxKernel.K.«stockOptionBenefit»] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Farming income",
    statute := "ITA ss. 9, 28 (income from farming is business income; cash method), s. 31 (restricted farm loss); CPP Act s. 13",
    taxable := fun a _ => TaxKernel.K.«farmIncome».int a, acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«homeLoanInterest», who := .household, name := "Interest on a home mortgage",
    statute := "ITA s. 18 (1) (h) (personal or living expenses not deductible); s. 20 (1) (c) requires an income-earning purpose",
    taxable := fun h _ => TaxKernel.K.«homeLoanInterest».int h, acts := [] },
  -- ITA s. 20(1)(c)(i): interest on "borrowed money used for the purpose of earning income" is deducted in the PIT base by Cover.resOf, without changing employment earnings.
  { key := TaxKernel.K.«investmentLoanInterest», who := .household, name := "Interest on money borrowed to earn income from property",
    statute := "ITA s. 20(1)(c)(i) (interest on borrowed money used for the purpose of earning income); ITA s. 3 (income calculation)",
    taxable := fun h _ => TaxKernel.K.«investmentLoanInterest».int h, acts := [] },
  { key := TaxKernel.K.«tuitionPaid», who := .household, name := "Tuition tax credit",
    statute := inCite y26 "ITA ss. 117 (2) (a), 118.5 (1) (a), 118.81, 118.9, 248 (1) (14.5 % appropriate percentage for 2025; transfer to a parent capped at $5,000 per child)"
      "ITA ss. 117 (2) (a), 118.5 (1) (a), 118.81, 118.9, 248 (1) (14 % appropriate percentage from 2026; transfer to a parent capped at $5,000 per child)",
    taxable := fun h _ =>
      let nk := ((TaxKernel.K.«children».arr h).toList).length
      let base := if nk > 0 then min (pos (TaxKernel.K.«tuitionPaid».int h)) (5000 * nk) else pos (TaxKernel.K.«tuitionPaid».int h)
      bp base (if y26 then 1400 else 1450),
    acts := [.credit "Tuition tax credit" 10000 (-1) false] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Income from property transferred to a minor attributed to the parent",
    statute := "ITA s. 74.1 (2) (income from property transferred or lent to a related minor is the transferor's), s. 74.5",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 18 then TaxKernel.K.«childInvestmentIncome».int c else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own income tax and contributions on employment income",
    statute := "ITA ss. 2, 5 (employment income taxed on the child); CPP Act s. 12 (1) (a) (under 18 exempt); EI Act s. 5 (2) (i) (non-arm's-length employment excluded)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c && TaxKernel.K.«age».int c < 18 then 0 else TaxKernel.K.«childEarnings».int c,
    acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own income tax on non-arm's-length employment",
    statute := "ITA ss. 2, 5; CPP Act s. 12 (1) (a); EI Act s. 5 (2) (i) (minor employed by parent: PIT only, no CPP or EI)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c && TaxKernel.K.«age».int c < 18 then TaxKernel.K.«childEarnings».int c else 0,
    acts := [.ownPit TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Wages paid to the child deducted from the parent's business",
    statute := "ITA ss. 9, 18 (1) (a), 67 (reasonable wages for services actually rendered)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c then TaxKernel.K.«childEarnings».int c else 0, acts := [.sub TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Board and lodging benefit",
    statute := "ITA s. 6 (1) (a) (value of board, lodging and other benefits included in employment income); CPP Act s. 12",
    taxable := fun a _ => TaxKernel.K.«employerHousingValue».int a, acts := [.add TaxKernel.K.«wages» .income] },
  -- ITA ss. 12(1)(c), 146.2(6), 149(1)(u.2): interest outside the account remains taxable;
  -- an account amount is deducted from reported interest/dividends only when those fields include it.
  { key := TaxKernel.K.«taxFavouredAccountIncome», who := .household, name := "Income arising in a tax-free savings account (interest)",
    statute := "ITA s. 12(1)(c) (interest outside the account taxable), ss. 146.2(6), 149(1)(u.2) (qualifying TFSA trust income exempt)",
    taxable := fun h _ => if TaxKernel.K.«taxFavouredAccountIncomeIncludedInTaxableIncome».bool h
      then 0 - min (pos (TaxKernel.K.«taxFavouredAccountIncome».int h)) (pos (TaxKernel.K.«interest».int h)) else 0,
    acts := [.add TaxKernel.K.«interest» .income] },
  { key := TaxKernel.K.«taxFavouredAccountIncome», who := .household, name := "Income arising in a tax-free savings account (dividends)",
    statute := "ITA s. 12(1)(c) (interest outside the account taxable), ss. 146.2(6), 149(1)(u.2) (qualifying TFSA trust income exempt)",
    taxable := fun h _ => if TaxKernel.K.«taxFavouredAccountIncomeIncludedInTaxableIncome».bool h
      then 0 - min (pos (TaxKernel.K.«taxFavouredAccountIncome».int h - pos (TaxKernel.K.«interest».int h))) (pos (TaxKernel.K.«dividends».int h)) else 0,
    acts := [.add TaxKernel.K.«dividends» .income] },
  { key := TaxKernel.K.«unusedContributionRoom», who := .adult, name := "Unused contribution room from preceding years",
    statute := "Income Tax Act s. 146.6 (1) (annual FHSA limit and FHSA carryforward definitions), (5) (deduction; annual limit and lifetime cap)",
    taxable := fun a _ => pos (TaxKernel.K.«unusedContributionRoom».int a), acts := [.copy TaxKernel.K.«fhsaCarryForward»] },
  { key := TaxKernel.K.«taxFavouredAccountContribution», who := .adult, name := "Contribution to a first home savings account",
    statute := "Income Tax Act s. 146.6(1), (5) (FHSA deduction limited by current annual, carried and lifetime participation room)",
    taxable := fun a _ => pos (TaxKernel.K.«taxFavouredAccountContribution».int a), acts := [.copy TaxKernel.K.«fhsaContribution»] } ]

def rules25 : List Rule := caRules false
def rules26 : List Rule := caRules true

def disp25 : List DispRule := [
  { key := TaxKernel.K.«buyerConnected», name := "Disposition to a person not dealing at arm's length",
    statute := "ITA s. 69 (1) (b) (proceeds deemed to be fair market value when the price is lower), s. 251 (related persons)",
    rw := connectedRw 10000 false },
  { key := TaxKernel.K.«acquiredBy», name := "Cost of property received by gift, on death or from a spouse",
    statute := "ITA s. 69 (1) (c) (gift: acquired at fair market value), s. 70 (5) (death: fair market value), s. 73 (1) (spouse: rollover at the transferor's cost)",
    rw := basisRw true true false },
  { key := TaxKernel.K.«donatedToCharity», name := "Gift of publicly listed securities to a registered charity",
    statute := "ITA s. 38 (a.1) (taxable capital gain nil), s. 118.1 (credit on the fair market value)",
    rw := charityRw true true } ]

def disp26 : List DispRule := disp25

end CaGlobal.HouseholdConcepts

namespace CaGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m

end CaGlobal.HouseholdConcepts



-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : CaGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : CaGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : CaGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : CaGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : CaGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : CaGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard CaGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard CaGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (CaGlobal.HouseholdConcepts.arr (CaGlobal.HouseholdConcepts.hhJ (CaGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (CaGlobal.HouseholdConcepts.num a "selfEmployment", CaGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (CaGlobal.HouseholdConcepts.arr (CaGlobal.HouseholdConcepts.hhJ (CaGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (CaGlobal.HouseholdConcepts.num a "selfEmployment", CaGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (CaGlobal.HouseholdConcepts.arr (CaGlobal.HouseholdConcepts.hhJ (CaGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (CaGlobal.HouseholdConcepts.num a "selfEmployment", CaGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end

-- provenance: property (L057 reviewer D14: the typed key test agrees with the name test it replaced on every rule of the lists the code runs on)
#guard (CaGlobal.HouseholdConcepts.rules25 ++ CaGlobal.HouseholdConcepts.rules26).all fun r => r.acts.all fun a => match a with | .alias k => (k == TaxKernel.K.«stockOptionBenefit») == (k.name == "stockOptionBenefit") | _ => true
