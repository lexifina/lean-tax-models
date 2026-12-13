import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import KeTax.Basic
import KeGlobal.Y2026.Pit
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
* `deduct`: the part is deducted from the person's income (wages, then self-employment, then pension): income tax only;
* `flat`, `scale`: a separate tax on the part (a flat rate or a band schedule);
* `spread f n`: n times the income tax on a 1/n share stacked on the person's income (averaging rules);
* `credit`: a credit against income tax (rate × amount, capped; non-refundable unless stated);
* `own f`: the child's own return (a one-person household of the child's age);
* `alias k`: the amount is given to the key the model already reads for this rule.
Disposal rules rewrite a disposal (market value substituted, cost basis from the transferor, removal of a gift to a
charity) and book the difference of every charge.
-/

namespace KeGlobal.HouseholdConcepts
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
  /-- deduction from taxable income after the salary-based contributions are computed -/
  | deductPit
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

/-- Kenya PIT on taxable income, using Head B and personal relief in each key. -/
def kePitAt (ti : Int) : Int :=
  let ti := pos ti
  pos (KeTax.sched.tax Rule.unitDown ti - (if ti > 0 then KeTax.personalRelief else 0))

/-- Taxable wages after the NSSF, SHIF, and housing-levy deductions calculated from gross pay. -/
def keTaxableAfterPayroll (m : GlobalModel) (c : HouseholdLine) (a : Adult) : Int :=
  let w5 := (c.bool? "w5Contrib").getD true
  if m.year == 2026 then
    (KeGlobal.Y2026.Pit.person26 (c.int? "nssfUEL") a w5).taxable
  else
    let uel := (c.int? "nssfUEL").getD (if w5 then KeTax.nssfUELYear3 else KeTax.nssfLEL)
    (KeTax.person uel a w5).taxable

def adultFields : List String := ["wages", "selfEmployment", "pension", "age"]

/-- Add to a field of adult `i` (an adult field) or of the household (any other field). -/
def addTo (h : Json) (i : Nat) (field : String) (x : Int) : Json :=
  if adultFields.contains field then mapIdx h "adults" i (fun a => addI a field x) else addI h field x

structure St where
  g : CanonGlobal
  out : List Charge := []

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
    { g := g', out := st.out ++ delta m args g g' hd r.name r.statute x }
  | .deduct =>
    let g' := withHh g (mapIdx h "adults" ai (fun a => deductFrom a x))
    { g := g', out := st.out ++ delta m args g g' .pit r.name r.statute x }
  | .deductPit =>
    let c := g.household
    let a := c.adults.getD ai { age := 0, wages := 0, selfEmployment := 0, pension := 0 }
    let base := keTaxableAfterPayroll m c a
    let d := kePitAt (base - x) - kePitAt base
    if d == 0 then st else
      { st with out := st.out ++ [flatCharge .pit r.name d (statute := r.statute) (base := x)] }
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
    { g := g', out := st.out ++ delta m args g g' .every r.name r.statute x }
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
    { g := g', out := st.out ++ delta m args g g' hd r.name r.statute x }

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

def present (rs : List Rule) (ds : List DispRule) (g : CanonGlobal) : Bool :=
  let h := hhJ g
  rs.any (fun r => (people r h).any (fun (_, p) => has p r.key)) || ds.any (fun r => (dispOf g).any (fun d => has d r.key))

def runAll (m : GlobalModel) (rs : List Rule) (ds : List DispRule) (args : List String) (g : CanonGlobal) : List Charge :=
  let st := runDisp m args ds { g := g }
  (rs.foldl (runRule m args (hhJ g)) st).out

def family (m : GlobalModel) (rs : List Rule) (ds : List DispRule) : Family :=
  { name := "household concepts (optional inputs)", covers := [],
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

end KeGlobal.HouseholdConcepts

namespace KeGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Kenya (Income Tax Act, Cap. 470; kenyalaw.org, kra.go.ke) -/

/-- ITA s. 12C (1): turnover tax applies where turnover "is more than one million shillings but does not exceed
or is not expected to exceed twenty-five million shillings" (lower bound strict). -/
def keTotLower : Int := 1000000
def keTotUpper : Int := 25000000

def keTot (a : Json) : Bool := TaxKernel.K.«simplifiedRegime».bool a && TaxKernel.K.«businessRevenue».int a > keTotLower && TaxKernel.K.«businessRevenue».int a ≤ keTotUpper

-- provenance: statute (ITA Cap. 470 s. 12C(1) "more than one million shillings but does not exceed ... twenty-five million shillings": 1,000,000 out, 1,000,001 in, 25,000,000 in, 25,000,001 out)
#guard [1000000, 1000001, 25000000, 25000001].map (fun r => keTot (Json.mkObj [("simplifiedRegime", Json.bool true), ("businessRevenue", Json.num (Lean.JsonNumber.fromInt r))])) == [false, true, true, false]

def rules25 : List Rule := [
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Employer contributions to a registered scheme above KES 30,000 a month",
    statute := "Income Tax Act Cap. 470 s. 5 (4) (c) proviso (registered-scheme excess inclusion only where the employer is not chargeable to tax); s. 22A (2) (employer deduction limit)",
    taxable := fun a _ => if TaxKernel.K.«employerNotChargeable».bool a then pos (TaxKernel.K.«employerPensionContribution».int a - 360000) else 0, /- ITA s. 5 (4) (c), KRA official consolidation as at 2026-07-01: "Provided that this paragraph shall not apply to any contributions paid by an employer who is not a person chargeable to tax"; absent flag means the employer is chargeable. URL https://www.kra.go.ke/images/publications/Income-Tax-Act-2026.pdf; SHA-256 ef818d43b034941e98c03fd53a544eb4e494698f92b39e605ef744d8722a8d81. -/
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Car benefit",
    statute := "Income Tax Act s. 5 (2) (a) and the Commissioner's prescribed rates (2 % a month of the initial cost of the vehicle, if higher than the prescribed rate)",
    taxable := fun a _ => bp (TaxKernel.K.«companyCarListPrice».int a) 2400, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Housing benefit",
    statute := "Income Tax Act s. 5 (3) (housing: the higher of 15 % of total income and the fair market rent)",
    taxable := fun a _ => max (TaxKernel.K.«employerHousingValue».int a) (bp (TaxKernel.K.«wages».int a) 1500), acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Income tax on business income",
    statute := "Income Tax Act s. 3 (2) (a), s. 15 (gains or profits from business)",
    taxable := fun a _ => if keTot a then 0 else pos (TaxKernel.K.«businessRevenue».int a - TaxKernel.K.«businessCosts».int a), acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Turnover tax",
    statute := "Income Tax Act s. 12C (1.5 % of gross turnover between KES 1 million and KES 25 million)",
    taxable := fun a _ => if keTot a then TaxKernel.K.«businessRevenue».int a else 0, acts := [.flat "Turnover tax" 150] },
  /- Income Tax Act s. 15(3)(b): "the amount of interest not exceeding three hundred and sixty thousand shillings"; it must be paid to one of the first six Fourth Schedule institutions, applied to construction, purchase or improvement, and the premises must be occupied for residence in that year. The provisos reduce a part-year claim and limit a person to one residence. `homeLoanEligible` is the input flag for those facts; `homeLoanInterest` must already reflect any part-year reduction. Official KRA consolidation as at 2026-07-01, https://www.kra.go.ke/images/publications/Income-Tax-Act-2026.pdf, SHA-256 ef818d43b034941e98c03fd53a544eb4e494698f92b39e605ef744d8722a8d81. -/
  { key := TaxKernel.K.«homeLoanInterest», who := .household, name := "Mortgage interest deduction",
    statute := "Income Tax Act Cap. 470 s. 15(3)(b): interest on money borrowed from one of the first six Fourth Schedule institutions and used to construct, purchase or improve premises occupied for residential purposes; part-year reduction; one residence",
    taxable := fun h _ => if TaxKernel.K.«homeLoanEligible».bool h then min (pos (TaxKernel.K.«homeLoanInterest».int h)) 360000 else 0, acts := [.deductPit] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Withholding tax on the child's interest",
    statute := "Income Tax Act s. 35 (1) (h), Third Schedule (15 % final withholding on interest)",
    taxable := fun c _ => TaxKernel.K.«childInvestmentIncome».int c, acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "PAYE of the child",
    statute := "Income Tax Act s. 3 (2) (a) (ii), s. 37",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end KeGlobal.HouseholdConcepts

namespace KeGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m

end KeGlobal.HouseholdConcepts



-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : KeGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : KeGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : KeGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : KeGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : KeGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : KeGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- B1 helper tests: end

-- O9B pins (2026 key; rules26 = rules25): begin
namespace KeGlobal.HouseholdConcepts.O9BPins
open KeGlobal.HouseholdConcepts Lean
def ruleTax (nm : String) (j : Json) : Option Int := ((rules26.find? (·.name == nm)).map fun r => r.taxable j Json.null)
def jn (k : TaxKernel.InputKey) (v : Int) : String × Json := (k.name, Json.num (Lean.JsonNumber.fromInt v))
/- ITA Cap. 470 s. 5 (4) (c) proviso (ii) with s. 22A (1)(c): "three hundred and sixty thousand shillings";
   employer contribution 487,321, employer not chargeable: 487,321 - 360,000 = 127,321. -/
-- provenance: statute (ITA s. 5 (4) (c) proviso, s. 22A (1) (c), KRA consolidation 2026, law/ke_income_tax_act_2026_kra_official.pdf.txt lines 1994-2001 and 4240-4244)
#guard ruleTax "Employer contributions to a registered scheme above KES 30,000 a month"
  (Json.mkObj [jn TaxKernel.K.«employerPensionContribution» 487321, (TaxKernel.K.«employerNotChargeable».name, Json.bool true)]) == some 127321
/- ITA s. 5 (2C) (c): "in 1998 and subsequent years of income, 2% of the initial expenditure on the vehicle" per month;
   12 months x 2 % = 24 % a year: 3,456,789 x 2400 / 10000 = 829,629.36 -> 829,629 (integer division). -/
-- provenance: statute (ITA s. 5 (2B), (2C) (c), KRA consolidation 2026, law/ke_income_tax_act_2026_kra_official.pdf.txt lines 1848-1875)
#guard ruleTax "Car benefit" (Json.mkObj [jn TaxKernel.K.«companyCarListPrice» 3456789]) == some 829629
/- ITA s. 5 (3) (d): "an amount equal to ﬁfteen per centum of the gains or proﬁts from his employment";
   wages 2,345,670, declared value 100: 2,345,670 x 15 % = 351,850.5 -> 351,850 > 100. -/
-- provenance: statute (ITA s. 5 (3) (d), KRA consolidation 2026, law/ke_income_tax_act_2026_kra_official.pdf.txt line 1902)
#guard ruleTax "Housing benefit" (Json.mkObj [jn TaxKernel.K.«employerHousingValue» 100, jn TaxKernel.K.«wages» 2345670]) == some 351850
/- ITA Third Schedule Head B para 9: "The rate of turnover tax shall be one point ﬁve percent of the gross receipts" = 150 bp. -/
-- provenance: statute (ITA Third Schedule Head B para 9, KRA consolidation 2026, law/ke_income_tax_act_2026_kra_official.pdf.txt line 7920)
#guard ((rules26.find? (·.name == "Turnover tax")).map fun r => r.acts.map fun a => match a with | .flat _ b => b | _ => -1) == some [150]
/- ITA s. 15 (3) (b): "the amount of interest not exceeding three hundred and sixty thousand shillings";
   interest 412,345, eligible: min(412,345, 360,000) = 360,000. -/
-- provenance: statute (ITA s. 15 (3) (b), KRA consolidation 2026, law/ke_income_tax_act_2026_kra_official.pdf.txt line 2993)
#guard ((rules26.find? (·.name == "Mortgage interest deduction")).map fun r => r.taxable (Json.mkObj [jn TaxKernel.K.«homeLoanInterest» 412345, (TaxKernel.K.«homeLoanEligible».name, Json.bool true)]) Json.null) == some 360000
end KeGlobal.HouseholdConcepts.O9BPins
-- O9B pins: end
