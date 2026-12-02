import TaxKernel.Global
import ITTax.PensionCoord
import TaxKernel.Global2.MultiYear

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

namespace ItGlobal.HouseholdConcepts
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
  | add (field : String) (heads : Heads)
  | businessSocial (ordinary : Bool)
  | employerPensionIncome
  | principalHomeInterest
  | deduct
  | flat (name : String) (rateBp : Int)
  | scale (name : String) (bands : List (Int × Int)) (multBp : Int)
  | spread (field : String) (n : Int)
  | credit (name : String) (rateBp : Int) (cap : Int) (refundable : Bool)
  | own (field : String)
  /-- the child's own return, income tax only -/
  | ownPit (field : String)
  | alias (key : String)
  /-- the concept's own value (any JSON) passed to the model's household or person input `field` -/
  | copy (field : String)
  /-- a couple taxed as two single persons: the first adult with the children and the household's other income,
  the second adult alone -/
  | separate
  /-- a separate levy at a flat rate under heading `o`, borne by `bearer` -/
  | levy (o : Oecd) (bearer : Bearer) (level : Level) (name : String) (rateBp : Int)
  /-- subtract the part from adult 1's `field` (an expense of the parent's business), headings `heads` -/
  | sub (field : String) (heads : Heads)
  /-- taxed separately at the person's average income-tax rate on the year's other income -/
  | average (name : String)
  deriving Inhabited

structure Rule where
  key : String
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
  key : String
  name : String
  statute : String
  /-- the disposal as the statute reads it (`none`: no disposal for the tax) and an amount added to `charitable` -/
  rw : Json → Option Json × Int

/-! ## Generic part -/

def hhJ (g : CanonGlobal) : Json := g.household.raw

def withHh (g : CanonGlobal) (h : Json) : CanonGlobal :=
  match parseCanon h with
  | .ok c => { g with household := c, raw := if has g.raw "household" then g.raw.setObjVal! "household" h else h }
  | .error _ => g

def chargesOf (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge := (m.computeGlobal args g).charges

def sumOf (cs : List Charge) (o : Oecd) (b : Bearer) (l : Level) : Int :=
  isum ((cs.filter (fun c => c.oecd == o && c.bearer == b && c.level == l)).map (·.due))

def pitOf (cs : List Charge) : Int := isum ((cs.filter (fun c => c.oecd == .pit)).map (·.due))

def personalCreditRoom (model : GlobalModel) (args : List String) (household : Canon) (index : Nat) : Int :=
  let details := (model.pit args household).getObjValD "detail"
  match (details.getObjValD s!"adult{index + 1}").getObjValD "impostaNetta" with
  | .num amount => pos (divR .halfUp amount.mantissa ((10 : Int) ^ amount.exponent))
  | _ => 0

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
  let w := min x (pos (num a "wages"))
  let s := min (x - w) (pos (num a "selfEmployment"))
  let p := min (x - w - s) (pos (num a "pension"))
  addI (addI (addI a "wages" (-w)) "selfEmployment" (-s)) "pension" (-p)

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
  isum (((arr g.raw "incomes").filter (fun j => kindName (str j "kind") == kindName k && !flag j "foreign")).map
    (fun j => pos (num j "amount")))

/-- Reduce the domestic income records of a kind by `d`, record by record. -/
def cutIncomes (g : CanonGlobal) (k : String) (d : Int) : CanonGlobal :=
  if d ≤ 0 then g else
  let (ys, _) := (arr g.raw "incomes").foldl (fun (acc : List Json × Int) j =>
    let (out, left) := acc
    if left > 0 && kindName (str j "kind") == kindName k && !flag j "foreign" then
      let c := min left (pos (num j "amount"))
      (out ++ [setI j "amount" (num j "amount" - c)], left - c)
    else (out ++ [j], left)) ([], d)
  { g with incomes := ys.map parseIncome, raw := g.raw.setObjVal! "incomes" (Json.arr ys.toArray) }

/-- Deduct `x` from the incomes `fs` of adult `i` in order, each at most what it brings into the base. -/
def deductOn (g : CanonGlobal) (i : Nat) (fs : List String) (x : Int) : CanonGlobal :=
  (fs.foldl (fun (acc : CanonGlobal × Int) f =>
    let (g, left) := acc
    if left ≤ 0 then acc else
    let (n, r) := fieldRate f
    let h := hhJ g
    let isInc := n.startsWith "incomes:"
    let held := pos (if isInc then incAmt g ((n.splitOn ":").getD 1 "")
      else if adultFields.contains n then num ((arr h "adults").getD i Json.null) n else num h n)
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
  let cDiv := if field == "interest+dividends" then min x (max 0 (num ((arr (hhJ g) "children").getD i Json.null) "dividends")) else 0
  let hc := if field == "interest+dividends" then setI (setI hc "interest" (x - cDiv)) "dividends" cDiv
    else if adultFields.contains field then hc else setI hc field x
  let hc := ["region", "usState", "provinceDec31", "canton", "municipality", "state"].foldl
    (fun acc k => if has (hhJ g) k then acc.setObjVal! k ((hhJ g).getObjValD k) else acc) hc
  match parseCanon hc with
  | .ok c =>
    let raw := ["disposals", "transfers", "incomes", "assets", "purchases", "consumption", "property", "flows",
      "documents", "securitiesTrades", "gambling", "company", "incomePayers", "netWealth"].foldl
      (fun acc k => if has acc k then acc.setObjVal! k Json.null else acc) g.raw
    { g with household := c, incomes := [], assets := [], disposals := [], transfers := [], purchases := [],
             consumption := [], raw := if has g.raw "household" then raw.setObjVal! "household" hc else hc }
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
             consumption := [], raw := if has g.raw "household" then raw.setObjVal! "household" hc else hc }
  | .error _ => g

/-- Charges `a` less charges `b`, heading by heading. -/
def deltaCs (a b : List Charge) (name statute : String) (base : Int) : List Charge :=
  let keys := ((a ++ b).map (fun c => (c.oecd, c.bearer, c.level))).eraseDups
  keys.filterMap fun (o, br, lv) =>
    let d := sumOf a o br lv - sumOf b o br lv
    if d == 0 then none else some (flatCharge o name d (level := lv) (bearer := br) (statute := statute) (base := base))

def itCoeff (a : Json) : Int :=
  if str a "businessActivity" == "goods" then 4000 else if str a "businessActivity" == "profession" then 7800 else 6700

def professionalCoverage (person : Json) : Bool :=
  let scheme := str person "itProfessionalScheme"
  let covered := num person "wages" > 0 || num person "pension" > 0 || flag person "itOtherCompulsoryPensionCoverage"
  scheme == "professionalFund" || (covered && (scheme == "" || scheme == "gestioneSeparata"))

def professionalScope (person : Json) : Bool :=
  str person "businessActivity" == "profession" && professionalCoverage person

def directProfessionalNet (active : Bool) (person : Json) (income : Int) : Int :=
  let activities := [person.getObjValD "businessActivity", person.getObjValD "activityKind"]
  let profession := Json.str "profession"
  if !active || has person "businessRevenue" || flag person "simplifiedRegime" || !professionalCoverage person ||
      !activities.contains profession || !activities.all (fun value => value == .null || value == profession) then 0
  else if has person "itOrdinaryProfessionalComponent" then min (pos income) (pos (num person "itOrdinaryProfessionalComponent"))
  else pos income -- L. 335/1995 art. 2(26),(29): habitual professional net earnings, including non-exclusive work.

def recognizedProfessional (active : Bool) (person : Json) (income : Int) : Int :=
  max (directProfessionalNet active person income)
    (if professionalScope person then min (pos income) (pos (num person "itOrdinaryProfessionalComponent")) else 0)

def professionalBase (year : String) (person : Json) (cents : Int) : Int :=
  let maximum := if year == "2026" then 122295 else 120607
  let remaining := pos (maximum - pos (num person "itSeparateSchemeBaseAlreadyAssessed"))
  min (100 * remaining) (pos cents)

def professionalDue (year : String) (person : Json) (cents : Int) : Int :=
  if str person "itProfessionalScheme" == "professionalFund" then pos (num person "itProfessionalFundContributionDue")
  else divR .halfUp (professionalBase year person cents * 2400) (100 * BP) -- L. 335/1995 art. 2(26),(29); L. 247/2007 art. 1(79), L. 92/2012 art. 2(57).

def professionalCharges (year : String) (person : Json) (number : Nat) (base cents : Int) : List Charge :=
  let due := professionalDue year person cents
  if str person "itProfessionalScheme" == "professionalFund" then
    let name := if has person "itProfessionalFundContributionDue" then "Contributo alla cassa professionale dichiarato" else "Cassa professionale: importo non determinato"
    [flatCharge .sscSelf name due (level := .social) (event := s!"adult {number}")
      (statute := "L. 335/1995 art. 2 cc. 25-26; cassa professionale distinta, importo da dichiarare") (base := base)]
  else if due == 0 then [] else
    [flatCharge .sscSelf "Contributi Gestione separata, professionista con altra copertura" due (level := .social)
      (event := s!"adult {number}") (base := divR .halfUp (professionalBase year person cents) 100)
      (statute := "L. 335/1995 art. 2 cc. 18, 26, 29; L. 247/2007 art. 1 c. 79, L. 92/2012 art. 2 c. 57: 24% sul reddito effettivo")]

def runAct (m : GlobalModel) (args : List String) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :=
  let g := st.g
  let h := hhJ g
  let ai := if r.who == .adult then i else 0
  match a with
  | .principalHomeInterest =>
    let assessed := withHh g (h.setObjVal! "itAssessPrincipalHomeInterest" (toJson true))
    { st with g := assessed, out := st.out ++ delta m args g assessed .pit r.name r.statute x } -- TUIR arts. 11(3), 15(1)(b): carry the claimant's remaining national IRPEF forward.
  | .employerPensionIncome =>
    let year := if m.year == "2026" then 2026 else 2025
    let excess := ITTax.PensionCoord.employerExcessCents year x
    if excess == 0 then st else
      let updated := withHh g (mapIdx h "adults" ai (fun adult => adult.setObjVal! "itPayrollPensionInEmploymentBase" (toJson true)))
      { st with g := updated, out := st.out ++ delta m args g updated .pit r.name r.statute (divR .halfUp excess 100) }
  | .add field hd =>
    let g' := withHh g (if r.who == .child && adultFields.contains field then addTo h 0 field x else addTo h ai field x)
    { st with g := g', out := st.out ++ delta m args g g' hd r.name r.statute x }
  | .businessSocial ordinary =>
    if !professionalScope person then
      let updated := withHh g (addTo h ai "selfEmployment" x)
      { st with g := updated, out := st.out ++ delta m args g updated (if ordinary then .income else .ssc) r.name r.statute x }
    else
      let cents := if ordinary then 100 * x else bp (100 * pos (num person "businessRevenue")) (itCoeff person)
      let updated := if ordinary then withHh g (mapIdx (addTo h ai "selfEmployment" x) "adults" ai
          (fun adult => addI adult "itOrdinaryProfessionalComponent" x)) else g
      let income := if ordinary then delta m args g updated .pit r.name r.statute x else []
      let social := professionalCharges m.year person (ai + 1) x cents
      { st with g := updated, out := st.out ++ income ++ social }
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
    let c := if refundable then c0 else min c0 (personalCreditRoom m args g.household ai) -- TUIR art. 11(3): no local, separate, spouse or cash-transfer amounts.
    if c == 0 then st else { st with out := st.out ++ [flatCharge .pit name (-c) (statute := r.statute) (base := x)] }
  | .own field =>
    let gc := childLine g i (num person "age") field x
    let cs := (chargesOf m args gc).filter (Heads.income.sel)
    let cs := (cs.filter (fun c => c.due != 0)).map (fun c => { c with tax := s!"{r.name}: {c.tax}", event := s!"child {i + 1}" })
    { st with out := st.out ++ cs }
  | .ownPit field =>
    let gc := childLine g i (num person "age") field x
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
    match arr h "adults" with
    | a0 :: a1 :: _ =>
      let g1 := withHh g ((h.setObjVal! "adults" (Json.arr #[a0])).setObjVal! "married" (Json.bool false))
      let g2 := soloLine g a1
      { st with out := st.out ++ deltaCs (chargesOf m args g1 ++ chargesOf m args g2) (chargesOf m args g) r.name r.statute x }
    | _ => st
  | .levy o br lv name rate =>
    let t := bp x rate
    if t == 0 then st else
    { st with out := st.out ++ [flatCharge o name t (level := lv) (bearer := br) (statute := r.statute) (base := x)] }
  | .average name =>
    let a0 := (arr h "adults").getD ai Json.null
    let inc := pos (num a0 "wages" + num a0 "selfEmployment" + num a0 "pension")
    let t := if inc == 0 then 0 else x * pos (pitOf (chargesOf m args g)) / inc
    if t == 0 then st else { st with out := st.out ++ [flatCharge .pit name t (statute := r.statute) (base := x)] }
  | .sub field hd =>
    let g' := withHh g (mapIdx h "adults" ai (fun a => addI a field (-(min x (pos (num a field))))))
    { st with g := g', out := st.out ++ delta m args g g' hd r.name r.statute x }

def people (r : Rule) (h : Json) : List (Nat × Json) :=
  match r.who with
  | .adult => (arr h "adults").zipIdx.map (fun (a, i) => (i, a))
  | .child => (arr h "children").zipIdx.map (fun (a, i) => (i, a))
  | .household => [(0, h)]

def runRule (m : GlobalModel) (args : List String) (h0 : Json) (st : St) (r : Rule) : St :=
  let inputs := if r.who == .household then hhJ st.g else h0
  (people r inputs).foldl (fun st (i, p) =>
    if !has p r.key then st else
    let x := r.taxable p inputs
    if x == 0 then st else r.acts.foldl (runAct m args r i p x) st) st

def dispOf (g : CanonGlobal) : List Json := arr g.raw "disposals"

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
  let g1 := { g with disposals := ds1, raw := g.raw.setObjVal! "disposals" (Json.arr ys.toArray) }
  let g' := if chr == 0 then g1 else withHh g1 (addI (hhJ g1) "charitable" chr)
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
      let person := if r.who == .adult then (arr h0 "adults").getD i Json.null else h0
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

/-- A line without the concept keys: the family books nothing. -/
theorem family_none (m : GlobalModel) (rs : List Rule) (ds : List DispRule) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : present rs ds g = false) : (family m rs ds).run args g prev = [] := by
  simp [family, h]

def wrap (rs : List Rule) (ds : List DispRule) (m : GlobalModel) : GlobalModel :=
  if rs.isEmpty && ds.isEmpty then m else { m with families := m.families ++ [family m rs ds] }

/-- The model of each year with its year's rules (2025 rules before 2026). -/
def wrapDated (r25 r26 : List Rule) (d25 d26 : List DispRule) (d : DatedModel) : DatedModel :=
  { base := wrap r25 d25 d.base,
    years := d.years.map (fun m => if (m.year.toNat?.getD 2026) ≥ 2026 then wrap r26 d26 m else wrap r25 d25 m) }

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
  if !flag d "buyerConnected" || !has d "marketValueAtDisposal" then (some d, 0) else
  let mv := num d "marketValueAtDisposal"
  let p := num d "proceeds"
  let p' := if belowBp < 0 then p else if belowBp == 0 || p < bp mv belowBp then mv else p
  let p' := if lossOut && p' < num d "cost" + num d "costs" then num d "cost" + num d "costs" else p'
  (some (setI d "proceeds" p'), 0)

/-- The cost of an asset received by gift or on death: its value then (`mv`) or the transferor's cost (`carry`). -/
def basisRw (gift inh spouse : Bool) (d : Json) : Option Json × Int :=
  let k := str d "acquiredBy"
  let carry := (k == "gift" && !gift) || (k == "inheritance" && !inh) || (k == "spouseGift" && !spouse)
  let mvB := (k == "gift" && gift) || (k == "inheritance" && inh) || (k == "spouseGift" && spouse)
  if carry && has d "priorOwnerCost" then (some (setI d "cost" (num d "priorOwnerCost")), 0)
  else if mvB && has d "valueWhenAcquired" then (some (setI d "cost" (num d "valueWhenAcquired")), 0)
  else (some d, 0)

/-- A gift to a charity: no disposal when `noGain`; `deductMv`: its value is a gift to charity (`charitable`). -/
def charityRw (noGain deductMv : Bool) (d : Json) : Option Json × Int :=
  if !flag d "donatedToCharity" then (some d, 0) else
  let v := num d "proceeds"
  ((if noGain then none else some d), if deductMv then v else min v (num d "cost"))

/-- The disposal flag the model already reads for the same fact (`k`), set to true. -/
def flagRw (k : String) (d : Json) : Option Json × Int := (some (d.setObjVal! k (Json.bool true)), 0)

/-- A gift to a charity: no disposal when `noGain`; deduction `mode` 0 none, 1 the lower of cost and value, 2 value. -/
def charityRw2 (noGain : Bool) (mode : Nat) (d : Json) : Option Json × Int :=
  if !flag d "donatedToCharity" then (some d, 0) else
  let v := num d "proceeds"
  ((if noGain then none else some d), if mode == 2 then v else if mode == 1 then min v (num d "cost") else 0)

end ItGlobal.HouseholdConcepts

namespace ItGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Italy (TUIR, DPR 917/1986; D.Lgs. 252/2005; L. 190/2014; L. 207/2024; L. 199/2025; normattiva.it) -/

def itInc (a : Json) : Int := num a "wages" + num a "selfEmployment" + num a "pension"

/-- art. 15 c. 3-bis TUIR: detrazioni del 19 % in full up to 120.000 EUR of income, falling to nil at 240.000 EUR
(art. 15 c. 3-quater exempts mortgage interest under c. 1 lett. b) from this phase-out). -/
def itShare (inc x : Int) : Int := if inc ≤ 120000 then x else x * pos (240000 - inc) / 120000

/-- art. 16-ter c. 1-3 TUIR (L. 207/2024 art. 1 c. 10): ceiling on deductible expenses above 75.000 EUR. -/
def itOneriCeil (inc : Int) (nKids : Nat) : Int :=
  if inc ≤ 75000 then -1 else
  let base := if inc ≤ 100000 then 14000 else 8000
  let coeff := if nKids == 0 then 50 else if nKids == 1 then 70 else if nKids == 2 then 85 else 100
  base * coeff / 100

def priorWithin (person : Json) (key : String) (limit : Int) : Bool :=
  match person.getObjVal? key with
  | .error _ => true
  | .ok value => match value.getInt? with
    | .ok amount => 0 ≤ amount && amount ≤ limit
    | .error _ => false

def itForf (person household : Json) : Bool :=
  let year := num household "year"
  let receipts := num person "businessRevenue"
  flag person "simplifiedRegime" && (if year != 0 && year != 2025 && year != 2026 then receipts ≤ 85000 else
    !flag person "itForfetarioExcluded" && priorWithin person "itPriorAnnualizedBusinessReceipts" 85000 &&
    priorWithin person "itPriorGrossPersonnelCosts" 20000 && receipts ≤ 100000) -- L. 190/2014 art. 1(54),(57),(71): preceding-year qualification and current-year exit.

def itRules (y26 : Bool) : List Rule :=
  let penCite := if y26
    then "TUIR art. 10 c. 1 lett. e-bis) e art. 51 c. 2 lett. h); D.Lgs. 252/2005 art. 8 c. 4 (deducibili fino a 5.300 EUR dal 2026, L. 199/2025)"
    else "TUIR art. 10 c. 1 lett. e-bis) e art. 51 c. 2 lett. h); D.Lgs. 252/2005 art. 8 c. 4 (deducibili fino a 5.164,57 EUR)"
  let homeCite := if y26
    then "TUIR art. 15 c. 1 lett. b), c. 3-quater (19 % degli interessi fino a 4.000 EUR senza decalage c. 3-bis); art. 16-ter c. 5-bis (riduzione di 440 EUR oltre 200.000 EUR di reddito dal 2026)"
    else "TUIR art. 15 c. 1 lett. b), c. 3-quater (19 % degli interessi fino a 4.000 EUR, escluso dal decalage di cui al c. 3-bis)"
  let tuitCite := if y26
    then "TUIR art. 15 c. 1 lett. e-bis) (19 % delle spese per la frequenza scolastica fino a 1.000 EUR per alunno, L. 207/2024 art. 1 c. 13), c. 3-bis; art. 16-ter c. 1-3, 5-bis"
    else "TUIR art. 15 c. 1 lett. e-bis) (19 % delle spese per la frequenza scolastica fino a 1.000 EUR per alunno, L. 207/2024 art. 1 c. 13), c. 3-bis; art. 16-ter c. 1-3"
  [
  { key := "employeeShareBenefit", who := .adult, name := "Azioni assegnate ai dipendenti",
    statute := "TUIR art. 51 c. 1 e c. 2 lett. g) (azioni offerte alla generalità dei dipendenti esenti fino a 2.065,83 EUR; altrimenti reddito di lavoro dipendente)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then pos (x - 2065) else x, acts := [.add "wages" .income] },
  { key := "investmentLoanInterest", who := .household, name := "Interessi passivi su finanziamenti per investimenti",
    statute := "TUIR art. 45 c. 1 (il reddito di capitale è costituito dagli interessi e proventi senza alcuna deduzione)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [] },
  { key := "retirementLumpSum", who := .adult, name := "Prestazione in capitale della previdenza complementare",
    statute := "D.Lgs. 252/2005 art. 11 c. 6 (ritenuta a titolo d'imposta del 15 %, ridotta di 0,30 punti per ogni anno oltre il quindicesimo di partecipazione, fino al 9 %)",
    taxable := fun a _ => bp (num a "retirementLumpSum") (max 900 (1500 - 30 * pos (num a "serviceYears" - 15))),
    acts := [.flat "Ritenuta sulla prestazione in capitale" 10000] },
  { key := "employerPensionContribution", who := .adult, name := "IRPEF: contributi alla previdenza complementare oltre il limite deducibile",
    statute := penCite,
    taxable := fun a _ => pos (num a "employerPensionContribution"), acts := [.employerPensionIncome] },
  { key := "employerPensionContribution", who := .adult, name := "Contributo di solidarietà INPS (previdenza complementare)",
    statute := "D.Lgs. 252/2005 art. 16 c. 1; D.L. 103/1991 art. 9-bis conv. L. 166/1991 (contributo di solidarietà del 10 % a carico del datore di lavoro sulle contribuzioni alla previdenza complementare)",
    taxable := fun a _ => pos (num a "employerPensionContribution"),
    acts := [.levy .sscEmployer .employer .social "Contributo di solidarietà INPS" 1000] },
  { key := "businessRevenue", who := .adult, name := "Reddito d'impresa o di lavoro autonomo (regime ordinario)",
    statute := "TUIR artt. 54, 56, 66 (ricavi o compensi meno spese)",
    taxable := fun a household => if itForf a household then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.businessSocial true] },
  { key := "businessRevenue", who := .adult, name := "Imposta sostitutiva del regime forfetario",
    statute := "L. 190/2014 art. 1 cc. 54, 57, 64, 71 (anno precedente: compensi ragguagliati 85.000 EUR e spese di lavoro indicate 20.000 EUR; cessazione nell'anno oltre 100.000 EUR; allegato 4: commercio 40 %, professioni 78 %, altre attività 67 %; imposta sostitutiva 15 %)",
    taxable := fun a household => if itForf a household then bp (num a "businessRevenue") (itCoeff a) else 0,
    acts := [.flat "Imposta sostitutiva (regime forfetario)" 1500, .businessSocial false] },
  { key := "employerHousingValue", who := .adult, name := "Fabbricato concesso in uso al dipendente",
    statute := "TUIR art. 51 c. 4 lett. c) (rendita catastale o canone di locazione, meno quanto trattenuto); art. 51 c. 1",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "homeLoanInterest", who := .household, name := "Detrazione interessi mutuo abitazione principale",
    statute := homeCite ++ "; TUIR art. 11 c. 3; D.Lgs. 446/1997 art. 49: onere qualificato del primo contribuente",
    taxable := fun h _ => pos (num h "homeLoanInterest"), acts := [.principalHomeInterest] },
  { key := "tuitionPaid", who := .household, name := "Detrazione spese di istruzione",
    statute := tuitCite,
    taxable := fun h _ =>
      let inc := itInc ((arr h "adults").getD 0 Json.null)
      let nKids := (arr h "children").length
      let b0 := min (pos (num h "tuitionPaid")) (1000 * max 1 nKids)
      let b1 := capAt (itOneriCeil inc nKids) b0
      let c0 := bp (itShare inc b1) 1900
      let cutUsed := if has h "homeLoanInterest" then min 440 (bp (min (pos (num h "homeLoanInterest")) 4000) 1900) else 0
      if y26 && inc > 200000 then pos (c0 - (440 - cutUsed)) else c0,
    acts := [.credit "Detrazione spese di istruzione" 10000 (-1) false] },
  { key := "childInvestmentIncome", who := .child, name := "Redditi del figlio minore imputati ai genitori (usufrutto legale)",
    statute := "TUIR art. 4 c. 1 lett. c) (i redditi dei figli minori soggetti all'usufrutto legale sono imputati per metà a ciascun genitore)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "Reddito di lavoro del figlio (tassazione propria)",
    statute := "TUIR art. 4 c. 1 lett. c) (esclusi i redditi di lavoro del minore); Cod. Civ. art. 324; TUIR art. 49",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

/-! model review, 2 Dec 2026. Income stated on a child under the ordinary income keys `dividends`, `interest` or
`unearnedIncome` (before: read by no rule, so the income was untaxed; only `childInvestmentIncome` was read). One rule
set per child: the first of the three keys present leads and takes the child's whole investment income. -/
def kidKeys : List String := ["dividends", "interest", "unearnedIncome"]
def kidLead (c : Json) (k : String) : Bool := (kidKeys.find? (fun q => has c q)) == some k
def kidDiv (c : Json) : Int := max 0 (num c "dividends")
def kidOrd (c : Json) : Int := max 0 (num c "interest") + max 0 (num c "unearnedIncome")
def kidAll (c : Json) : Int := kidDiv c + kidOrd c
def kidRulesFor (k : String) : List Rule := [
  { key := k, who := .child, name := "Redditi del figlio minore imputati ai genitori (usufrutto legale) (interest)",
    statute := "TUIR art. 4 c. 1 lett. c) (i redditi dei figli minori soggetti all'usufrutto legale sono imputati per metà a ciascun genitore); Cod. Civ. art. 324",
    taxable := fun c _ => if kidLead c k && (num c "age" < 18) then kidOrd c else 0, acts := [.add "interest" .pit] },
  { key := k, who := .child, name := "Redditi del figlio minore imputati ai genitori (usufrutto legale) (dividends)",
    statute := "TUIR art. 4 c. 1 lett. c) (i redditi dei figli minori soggetti all'usufrutto legale sono imputati per metà a ciascun genitore); Cod. Civ. art. 324",
    taxable := fun c _ => if kidLead c k && (num c "age" < 18) then kidDiv c else 0, acts := [.add "dividends" .pit] },
  { key := k, who := .child, name := "Redditi di capitale del figlio maggiorenne (tassazione propria)",
    statute := "TUIR art. 2 (soggetti passivi), art. 4 c. 1 lett. c) (solo i figli minori)",
    taxable := fun c _ => if kidLead c k && (num c "age" ≥ 18) then kidAll c else 0, acts := [.own "interest+dividends"] } ]
def kidRules : List Rule := kidRulesFor "dividends" ++ kidRulesFor "interest" ++ kidRulesFor "unearnedIncome"

def rules25 : List Rule := kidRules ++ itRules false
def rules26 : List Rule := kidRules ++ itRules true

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Costo dei beni acquisiti per successione o donazione",
    statute := "TUIR art. 68 c. 1 e c. 6 (successione: valore definito o dichiarato ai fini dell'imposta di successione; donazione: costo del donante)",
    rw := basisRw false true false },
  { key := "donatedToCharity", name := "Erogazione liberale in natura a un ente del Terzo settore",
    statute := "D.Lgs. 117/2017 art. 83 (detrazione 30 % fino a 30.000 EUR o deduzione nel limite del 10 % del reddito); DM 28 novembre 2019 (valore normale); la donazione non è una cessione a titolo oneroso (TUIR art. 67)",
    rw := charityRw true true } ]

def disp26 : List DispRule := disp25

end ItGlobal.HouseholdConcepts

namespace ItGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m
def outer (d : DatedModel) : DatedModel := outerDated rules25 rules26 disp25 disp26 d

end ItGlobal.HouseholdConcepts
