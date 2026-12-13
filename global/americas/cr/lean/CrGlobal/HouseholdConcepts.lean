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

namespace CrGlobal.HouseholdConcepts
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

end CrGlobal.HouseholdConcepts

namespace CrGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## CR: Ley 7092 del Impuesto sobre la Renta -/

def rules25 : List Rule := [
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "The child's own tax on investment income",
    statute := "Ley 7092 del Impuesto sobre la Renta (each individual is taxed on its own income; no rule attributes a minor's income to the parents)",
    taxable := fun c _ => TaxKernel.K.«childInvestmentIncome».int c, acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own tax on earnings",
    statute := "Ley 7092 del Impuesto sobre la Renta (employment income is taxed on the employee, the child included)",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Excess employer voluntary pension contribution (> 10 % of gross wages)",
    statute := "Ley 7983 art. 71 (SINALEVI v145867): employer contributions to the voluntary complementary pension regime are exempt from ISR and social charges up to 10 % of gross salary; the excess is taxable employment income",
    taxable := fun a _ => pos (pos (TaxKernel.K.«employerPensionContribution».int a) - bp (pos (TaxKernel.K.«wages».int a)) 1000),
    acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Employer-provided housing (salario en especie)",
    statute := "Ley 7092 art. 32 c) (SINALEVI v148972): 'Otros ingresos o beneficios similares ... incluyendo el salario en especie'",
    taxable := fun a _ => pos (TaxKernel.K.«employerHousingValue».int a),
    acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Statutory termination indemnity (Código de Trabajo, exempt)",
    statute := "Ley 7092 art. 35 c) (SINALEVI v148972): 'No serán gravados con este impuesto ... otras indemnizaciones que se perciban de acuerdo con las disposiciones del Código de Trabajo'",
    taxable := fun _ _ => 0,
    acts := [] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Employee share / option benefit (salario en especie)",
    statute := "Ley 7092 art. 32 a), b), c) (SINALEVI v148972): 'Sueldos, sobresueldos, salarios, premios, bonificaciones, gratificaciones... Otros ingresos o beneficios similares ... incluyendo el salario en especie' (no tax-favoured share-option scheme)",
    taxable := fun a _ => pos (TaxKernel.K.«employeeShareBenefit».int a),
    acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Individual agricultural income (Title I lucrative activity)",
    statute := "Ley 7092 arts. 1, 2, 15 c) (SINALEVI v148972): individual farming profits are taxed under Title I lucrative activities (no general individual agricultural exemption in art. 3)",
    taxable := fun a _ => pos (TaxKernel.K.«farmIncome».int a),
    acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Complementary pension regime benefit / lump sum (exempt)",
    statute := "Ley 7983 art. 71 bis (Ley N.° 9324 del 3 de septiembre de 2015, SINALEVI v145867): 'Las prestaciones o los beneficios derivados del Régimen Obligatorio y Voluntario de Pensiones Complementarias, previstos en esta ley, estarán exentos de toda clase de tributos'; Ley 7092 art. 28 bis inc. 1 (early-withdrawal clawback under art. 73 not modelled)",
    taxable := fun _ _ => 0,
    acts := [] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Individual business net profit (ordinary Title I regime)",
    statute := "Ley 7092 arts. 7 y 15 c) (SINALEVI v83/148972): 'La renta neta es el resultado de deducir de la renta bruta los costos y gastos útiles, necesarios y pertinentes para producir la utilidad o beneficio' (Régimen de Tributación Simplificada arts. 71-76 taxes purchases by activity decree, not modelled when simplifiedRegime=true)",
    taxable := fun a _ => if TaxKernel.K.«simplifiedRegime».bool a then 0 else pos (pos (TaxKernel.K.«businessRevenue».int a) - pos (TaxKernel.K.«businessCosts».int a)),
    acts := [.add TaxKernel.K.«selfEmployment» .income] },
  { key := TaxKernel.K.«homeLoanInterest», who := .household, name := "Personal home mortgage interest (non-deductible)",
    statute := "Ley 7092 arts. 9 b), 32 y 33 (SINALEVI v83/148972): 'No son deducibles de la renta bruta: ... b) Los costos o gastos que no hayan tenido su origen en el negocio, actividad u operación que dé lugar a rentas gravadas'; salary tax applies on total monthly remuneration with only art. 34 credits",
    taxable := fun _ _ => 0,
    acts := [] },
  { key := TaxKernel.K.«investmentLoanInterest», who := .household, name := "Investment loan interest (non-deductible)",
    statute := "Ley 7092 arts. 29 (3), 29 bis y 30 bis (1)(b) (SINALEVI v83/148972): movable capital income taxed gross ('sin posibilidad de deducción'); immovable capital income flat 15 % ('sin posibilidad de ninguna otra deducción'); capital-gains basis excludes financing interest ('excluidos los intereses de la financiación ajena')",
    taxable := fun _ _ => 0,
    acts := [] },
  { key := TaxKernel.K.«tuitionPaid», who := .household, name := "Personal education tuition (non-deductible)",
    statute := "Ley 7092 arts. 9 b), 32 y 33 (SINALEVI v83/148972): personal educational expenses are not deductible from salary or lucrative-activity income",
    taxable := fun _ _ => 0,
    acts := [] } ]

def rules26 : List Rule := rules25

/-- Ley 7092 art. 27 ter (3)(b)(ii) & DE 43198-H art. 36 c)(ii),(iv): spousal property division (bienes gananciales)
carries over the prior owner's acquisition value without step-up ('En ningún caso ... podrán dar lugar a la
actualización de los valores de los bienes o derechos recibidos'). Gift/inheritance left unchanged (statute silent). -/
def spouseCarryRw (d : Json) : Option Json × Int :=
  if TaxKernel.K.«acquiredBy».str d == "spouseGift" && TaxKernel.K.«priorOwnerCost».has d then
    (some (TaxKernel.K.«cost».setInt d (TaxKernel.K.«priorOwnerCost».int d)), 0)
  else (some d, 0)

def disp25 : List DispRule := [
  { key := TaxKernel.K.«donatedToCharity»,
    name := "Donation of asset to charity (exempt from capital gains)",
    statute := "Ley 7092 art. 28 bis inc. 10 & art. 27 ter (3)(d)(iii) (SINALEVI v148972): 'Las herencias, los legados y las donaciones respecto de sus perceptores y del donante'; 'No se computarán como pérdidas de capital ... iii. Las debidas a donaciones u obsequios'; art. 8 q) 10 % charitable deduction on Title I lucrative activities",
    rw := charityRw2 true 2 },
  { key := TaxKernel.K.«buyerConnected»,
    name := "Disposal to connected party at arm's-length market value",
    statute := "Ley 7092 art. 81 bis (SINALEVI v148972): 'Los contribuyentes que celebren operaciones con partes vinculadas ... están obligadas ... a determinar sus ingresos, costos y deducciones considerando ... los precios ... que pactarían entre personas o entidades independientes ... Esta valoración solo procederá cuando la acordada entre partes resulte en una menor tributación en el país'",
    rw := connectedRw 10000 false },
  { key := TaxKernel.K.«acquiredBy»,
    name := "Carryover cost basis on spousal property division (bienes gananciales)",
    statute := "Ley 7092 art. 27 ter (3)(b)(ii) (SINALEVI v83/148972) & DE 43198-H art. 36 c)(ii),(iv) (SINALEVI v139872): 'En la distribución de bienes gananciales, a consecuencia de la extinción del vínculo entre los cónyuges ... En ningún caso, los supuestos a que se refieren este inciso podrán dar lugar a la actualización de los valores de los bienes o derechos recibidos'",
    rw := spouseCarryRw } ]
def disp26 : List DispRule := disp25

-- Ley 7092 art. 27 ter (3)(b)(ii) guard: spouseGift carries over priorOwnerCost; other acquiredBy values unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (match (spouseCarryRw (Json.mkObj [("proceeds", (100000000 : Int)), ("cost", (80000000 : Int)), ("acquiredBy", "spouseGift"), ("priorOwnerCost", (40000000 : Int))])).1 with | some j2 => TaxKernel.K.«cost».int j2 == 40000000 | none => false)
#guard (match (spouseCarryRw (Json.mkObj [("proceeds", (100000000 : Int)), ("cost", (80000000 : Int)), ("acquiredBy", "inheritance"), ("priorOwnerCost", (40000000 : Int))])).1 with | some j2 => TaxKernel.K.«cost».int j2 == 80000000 | none => false)

-- Ley 7092 art. 81 bis guards: connected-party sale below MV raised to MV; at or above MV unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (match (connectedRw 10000 false (Json.mkObj [("proceeds", (60000000 : Int)), ("cost", (50000000 : Int)), ("buyerConnected", true), ("marketValueAtDisposal", (100000000 : Int))])).1 with | some j2 => TaxKernel.K.«proceeds».int j2 == 100000000 | none => false)
#guard (match (connectedRw 10000 false (Json.mkObj [("proceeds", (120000000 : Int)), ("cost", (50000000 : Int)), ("buyerConnected", true), ("marketValueAtDisposal", (100000000 : Int))])).1 with | some j2 => TaxKernel.K.«proceeds».int j2 == 120000000 | none => false)

end CrGlobal.HouseholdConcepts

namespace CrGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m

end CrGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : CrGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : CrGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : CrGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : CrGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : CrGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : CrGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- B1 helper tests: end
