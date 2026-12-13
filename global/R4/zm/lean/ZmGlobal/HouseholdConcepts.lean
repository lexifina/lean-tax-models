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
* `deduct`: the part is deducted from the person's income (wages, then self-employment, then pension): income tax only;
* `flat`, `scale`: a separate tax on the part (a flat rate or a band schedule);
* `spread f n`: n times the income tax on a 1/n share stacked on the person's income (averaging rules);
* `credit`: a credit against income tax (rate × amount, capped; non-refundable unless stated);
* `own f`: the child's own return (a one-person household of the child's age);
* `alias k`: the amount is given to the key the model already reads for this rule.
Disposal rules rewrite a disposal (market value substituted, cost basis from the transferor, removal of a gift to a
charity) and book the difference of every charge.
-/

namespace ZmGlobal.HouseholdConcepts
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

end ZmGlobal.HouseholdConcepts

namespace ZmGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## ZM: Income Tax Act, Cap. 323
* Small-business Turnover Tax (ITA Cap. 323 s. 64A & Ninth Schedule Part II) when `adult.simplifiedRegime = true`
  and `0 ≤ businessRevenue ≤ 5,000,000`:
  - 2025: Income Tax (Amendment) Act No. 22 of 2024 ss. 8 & 14 (b) (in operation 1 Jan 2025; held `R4/fetch/zm9/zm_act_12097.txt`
    lines 266-270): 0 % on first K12,000, 5 % on excess up to K5,000,000.
  - 2026: Income Tax (Amendment) (No. 2) Act No. 17 of 2025 ss. 7 (b) & 16 (b) (in operation 1 Jan 2026; held
    `R4/zm/law/zm_ita17_2025.pdf.txt` lines 228-232; corroborated by ZRA June 2026 `Turnover-Tax.pdf` p. 3 worked example):
    0 % on first K30,000, 5 % on excess up to K5,000,000.
* Otherwise (`simplifiedRegime` absent/false, or `businessRevenue > 5,000,000`): net business profit `pos (businessRevenue - businessCosts)`
  is taxed as self-employment income under ITA Cap. 323 ss. 14 (1), 17 (a), 29 (1) & Charging Schedule para 2 (1). -/

def zmArtisanalMining (asmCap : Int) (a : Json) : Bool :=
  -- ITA Cap. 323 s. 64A (2A) (b) & Ninth Schedule Part IV (Act No. 24 of 2022 ss. 4, 12 (b) [2025: <= K800,000]; Act No. 17 of 2025 s. 7 (c) [2026: <= K5,000,000])
  let act := TaxKernel.K.«businessActivity».str a
  (act == "artisanalMining" || act == "smallScaleMining") && 0 < TaxKernel.K.«businessRevenue».int a && TaxKernel.K.«businessRevenue».int a ≤ asmCap

def zmTot (a : Json) : Bool :=
  let act := TaxKernel.K.«businessActivity».str a
  TaxKernel.K.«simplifiedRegime».bool a && 0 ≤ TaxKernel.K.«businessRevenue».int a && TaxKernel.K.«businessRevenue».int a ≤ 5000000
    && act != "profession" && act != "consultancy" && act != "mining" && act != "artisanalMining" && act != "smallScaleMining" -- ITA Cap. 323 s. 64A (2) (Act 1/2005; Act 22/2024 s. 8 (a); Act 17/2025 s. 7 (b)): excludes consultancy services and mining operations

def rulesFor (totExempt : Int) (totStatute : String) (asmCap : Int) (asmStatute : String) : List Rule := [
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Income tax on net business income",
    statute := "Income Tax Act, Cap. 323 ss. 14 (1), 17 (a), 29 (1) & Charging Schedule para 2 (1) (net business profit taxed at progressive individual bands)",
    taxable := fun a _ => if zmTot a || zmArtisanalMining asmCap a then 0 else pos (TaxKernel.K.«businessRevenue».int a - TaxKernel.K.«businessCosts».int a),
    acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Turnover Tax (5 % above exempt band, up to K5 000 000)",
    statute := totStatute,
    taxable := fun a _ => if zmTot a then pos (TaxKernel.K.«businessRevenue».int a - totExempt) else 0,
    acts := [.flat "Turnover Tax (5 % on gross turnover above exempt band, up to K5 000 000)" 500] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Presumptive Tax on Artisanal and Small-Scale Mining (4 % of turnover less mineral royalty paid)",
    statute := asmStatute,
    taxable := fun a _ => if zmArtisanalMining asmCap a then pos (TaxKernel.K.«businessRevenue».int a - pos (TaxKernel.K.«mineralRoyaltyPaid».int a)) else 0,
    acts := [.flat "Presumptive Tax on Artisanal and Small-Scale Mining (4 % of gross turnover less mineral royalty paid)" 400] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Parental attribution of unmarried minor child's settled investment income",
    statute := "Income Tax Act, Cap. 323 s. 19 (1) & (7) (held owners/ZM/law/zm_ita_cap323.pdf, sha256 ee9fc06f...; unchanged 2025 & 2026 across Acts 2009-2025): income under a settlement (including transfer of assets or income) for the benefit of an unmarried child of the settlor under age 21 is deemed income of the settlor and not of any other person (preserves household incomePayers.interest.payer WHT rules under s. 82A & Charging Schedule para 7)",
    taxable := fun c _ => if TaxKernel.K.«age».int c < 21 then pos (TaxKernel.K.«childInvestmentIncome».int c) else 0,
    acts := [.add TaxKernel.K.«interest» .pit] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Adult child's own tax on investment income (age 21 or over)",
    statute := "Income Tax Act, Cap. 323 ss. 14 (1) & 19 (1) (held owners/ZM/law/zm_ita_cap323.pdf, sha256 ee9fc06f...): s. 19 (1) parental attribution ceases once the child has attained age 21; taxed in the child's own right",
    taxable := fun c _ => if 21 ≤ TaxKernel.K.«age».int c then pos (TaxKernel.K.«childInvestmentIncome».int c) else 0,
    acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Farming income tax (10 % maximum rate above K61 200 zero band)",
    statute := "Income Tax Act, Cap. 323 Charging Schedule para 5 (b) as amended by Income Tax (Amendment) Act No. 27 of 2011 (held zm_node3420_ita27_2011.pdf, p. 9: 'fifteen' -> 'ten') and Act No. 10 of 2012 (held zm_node3182_ita_2012.pdf, p. 6: farming and agro-processing) & s. 2 (1) (Act 15/2019 s. 2 (a)); unchanged 2025 & 2026: 10 % maximum rate on net farming income above unused K61 200 zero band",
    taxable := fun a _ =>
      let f := pos (TaxKernel.K.«farmIncome».int a)
      let otherInc := pos (TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a)
      let remZero := pos (61200 - otherInc)
      pos (f - remZero),
    acts := [.flat "Income tax on farming income (10 % maximum rate)" 1000] },
  { key := TaxKernel.K.«wagesForWorkAbroad», who := .adult, name := "Foreign-source employment income (outside Zambia territorial charge)",
    statute := "Income Tax Act, Cap. 323 s. 14 (1) (a) & s. 18 (1) (b)-(c) (held zm_ita_cap323.pdf: tax charges income from a source within or deemed within the Republic; employment exercised wholly outside Zambia is exempt except Government/statutory corporation service under s. 18 (1) (c))",
    taxable := fun _ _ => 0, acts := [] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Exempt termination / severance / gratuity benefit",
    statute := "Constitution of Zambia (Amendment) Act No. 2 of 2016 Arts. 188 (2) & 266 (held zm_node4834_const2_2016.pdf: 'A pension benefit shall be exempt from tax'; 'pension benefit' includes compensation, gratuity or similar allowance; confirmed in ZRA Pay-As-You-Earn-2025.pdf §7: gratuity, redundancy pay, severance pay / compensation for loss of office exempt from 5 Jan 2016)",
    taxable := fun _ _ => 0, acts := [] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Exempt retirement / pension lump sum",
    statute := "Constitution of Zambia (Amendment) Act No. 2 of 2016 Arts. 188 (2) & 266 and ITA Cap. 323 Second Schedule Part IV para 7 (b) & (q) (Act 43/2021 s. 11 (c); confirmed in ZRA Pay-As-You-Earn-2025.pdf §7: pension and refund/withdrawal of employee/employer pension contributions exempt)",
    taxable := fun _ _ => 0, acts := [] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Income tax on employee share and share-option benefits",
    statute := "Income Tax Act, Cap. 323 ss. 5 (1) & 17 (b) (held owners/ZM/law/zm_ita_cap323.pdf, sha256 ee9fc06f...: income received 'in money or money's worth, or in the form of any advantage' and 'emoluments'; corroborated in ZRA Income-Tax.pdf, sha256 4cb77e8b...: proceeds from shares/options under a share option scheme net of amount paid for acquisition or exercise; unchanged 2025 & 2026 under Acts 22/2024 & 17/2025; no statutory approved-scheme exemption)",
    taxable := fun a _ => pos (TaxKernel.K.«employeeShareBenefit».int a),
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Employer contribution to approved pension fund (not taxable to employee)",
    statute := "Income Tax Act, Cap. 323 s. 37 (1) as substituted by Act No. 16 of 2017 s. 5 & Act No. 22 of 2024 s. 4 (held R4/fetch/zm9/zm_act_12097.pdf, sha256 9f0b2709...: 'A deduction shall be allowed in ascertaining the gains or profits of an employer for a charge year of any amount paid during the charge year by the employer by way of contribution to an approved fund'; unchanged 2026 per Act 17/2025; not taxable emolument of employee under s. 17 (b))",
    taxable := fun _ _ => 0, acts := [] },
  { key := TaxKernel.K.«tuitionPaid», who := .household, name := "Personal/family tuition fees (non-deductible domestic or personal expense)",
    statute := "Income Tax Act, Cap. 323 s. 44 (a) (held owners/ZM/law/zm_ita_cap323.pdf, sha256 ee9fc06f...: 'No deduction is made in respect of ... the cost incurred by an individual in the maintenance of himself, his family or establishment, or which is a domestic or personal expense'; unchanged 2025 & 2026)",
    taxable := fun _ _ => 0, acts := [] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Personal-to-holder employer motor vehicle (non-cash benefit not taxable to employee)",
    statute := "Income Tax Act, Cap. 323 ss. 5 (1), 17 (b) & 44 (l) (held owners/ZM/law/zm_ita_cap323.pdf, sha256 ee9fc06f...: 'No deduction is made in respect of ... (l) the cost of any benefit advantage not capable of being turned into money or money's worth that is provided to employees, subject to such directions as shall be issued by the Commissioner-General'; official ZRA Tax Information page, held owners/ZM/law/zm_zra_tax_info_20261023.html, sha256 c8fa8ff6...: 'Benefits that cannot be converted into cash such as free residential housing owned and provided by the employer, canteen expenses, and personal to holder cars' are exempt from PAYE; unchanged 2025 & 2026; employer-side s. 44 (l) disallowance applies on employer return)",
    taxable := fun _ _ => 0, acts := [] },
  -- ITA Cap. 323 ss. 5 (1), 17 (b) & 44 (l): employer-provided non-cash residential housing exempt from PAYE (2025 & 2026)
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Employer-provided residential housing (non-cash benefit not taxable to employee)",
    statute := "Income Tax Act, Cap. 323 ss. 5 (1), 17 (b) & 44 (l) (held owners/ZM/law/zm_ita_cap323.pdf, sha256 ee9fc06f...: 'No deduction is made in respect of ... (l) the cost of any benefit advantage not capable of being turned into money or money's worth that is provided to employees, subject to such directions as shall be issued by the Commissioner-General'; official ZRA Tax Information page, held owners/ZM/law/zm_zra_tax_info_20261023.html, sha256 c8fa8ff6...: 'Benefits that cannot be converted into cash such as free residential housing owned and provided by the employer, canteen expenses, and personal to holder cars' are exempt from PAYE; unchanged 2025 & 2026; employer-side s. 44 (l) disallowance applies on employer return; cash housing allowances or employer payment of an employee's own rent liability remain taxable emoluments under s. 17 (b))",
    taxable := fun _ _ => 0, acts := [] },
  { key := TaxKernel.K.«investmentLoanInterest», who := .household, name := "Investment loan interest (non-deductible against final-WHT dividends/interest and gross Rental Income Turnover Tax)",
    statute := "Income Tax Act, Cap. 323 ss. 63 (1) (i) (held owners/ZM/law/zm_ita_cap323.pdf, sha256 ee9fc06f...: dividends subject to s. 81 WHT excluded from assessment), 64A (3A) & Charging Schedule para 5 (e) (Act 43/2021 s. 9, held R4/fetch/zm9/zm_act_9980.pdf; Act 22/2024 s. 15 (a) (ii), held R4/fetch/zm9/zm_act_12097.pdf: gross turnover tax on letting of property with no expense deductions), and 82A (final WHT on individual bank/bond interest, confirmed in ZRA Turnover-Tax.pdf §5); unchanged 2025 & 2026",
    taxable := fun _ _ => 0, acts := [] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act, Cap. 323 (employment income is taxed on the employee, the child included)",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Wages paid to the child deducted from the parent's business",
    statute := "Income Tax Act, Cap. 323 s. 29 (1) (a) (held owners/ZM/law/zm_ita_cap323.pdf, sha256 ee9fc06f...: 'in ascertaining business gains or profits in any charge year, there shall be deducted the losses and expenditure, other than of a capital nature, incurred in that year wholly and exclusively for the purposes of the business'; unchanged 2025 & 2026)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c then pos (TaxKernel.K.«childEarnings».int c) else 0,
    acts := [.sub TaxKernel.K.«selfEmployment» .pit] } ]

def rules25 : List Rule :=
  rulesFor 12000
    "Income Tax Act, Cap. 323 s. 64A & Ninth Schedule Part II (Act No. 22 of 2024 ss. 8, 14 (b), in operation 1 Jan 2025): 0 % to K12 000, 5 % above K12 000 up to K5 000 000 (excludes consultancy & mining)"
    800000
    "Income Tax Act, Cap. 323 s. 64A (2A) (b) & Ninth Schedule Part IV (Act No. 24 of 2022 ss. 4, 12 (b), held R4/fetch/zm9/zm_act_10830.pdf; unchanged for 2025): 4 % on gross turnover less mineral royalty paid up to K800 000"

def rules26 : List Rule :=
  rulesFor 30000
    "Income Tax Act, Cap. 323 s. 64A & Ninth Schedule Part II (Act No. 17 of 2025 ss. 7 (b), 16 (b), in operation 1 Jan 2026; ZRA Turnover Tax Guide June 2026 p. 3): 0 % to K30 000, 5 % above K30 000 up to K5 000 000 (excludes consultancy & mining)"
    5000000
    "Income Tax Act, Cap. 323 s. 64A (2A) (b) & Ninth Schedule Part IV (Act No. 24 of 2022 ss. 4, 12 (b) as amended by Act No. 17 of 2025 s. 7 (c), held R4/zm/law/zm_ita17_2025.pdf, in operation 1 Jan 2026): 4 % on gross turnover less mineral royalty paid up to K5 000 000"
def disp25 : List DispRule := [
  { key := TaxKernel.K.«buyerConnected», name := "Open market value on transfer to a connected person (PTT)",
    statute := "Property Transfer Tax Act Cap. 340 s. 5 (1)-(2) (held zm_ptt_cap340.pdf: realised value of land or shares is open market value as determined by the Commissioner-General; s. 5 (4) immediate-family actual-price exception not separately flagged)",
    rw := connectedRw 0 false },
  { key := TaxKernel.K.«donatedToCharity», name := "Gift of property to an approved Public Benefit Organisation (money's worth deduction)",
    statute := "Income Tax Act Cap. 323 s. 41 (1) (a) & (4) as replaced by Act No. 1 of 2009 s. 6 (donations in money or money's worth to approved PBOs deductible up to 15 % of assessable income; PTT Act Cap. 340 s. 6 (1) (d) exempts PBO transferors rather than private donors)",
    rw := charityRw2 false 2 } ]
def disp26 : List DispRule := disp25

end ZmGlobal.HouseholdConcepts

namespace ZmGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- L005 witness: the hypothesis `present rs ds g = false` of `family_none` holds for the rules `rules25` and
`disp25` and a household line without the concept keys, so `family_none` is not vacuous. -/
example : present rules25 disp25 { id := "w", household := { id := "w" } } = false := by decide

end ZmGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : ZmGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : ZmGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : ZmGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : ZmGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : ZmGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : ZmGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- B1 helper tests: end
