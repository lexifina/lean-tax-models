import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import DeTax.Params
import DeGlobal.Y2026.Social
import DeGlobal.Y2026.Pit.Years
import DeGlobal.Cover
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

namespace DeGlobal.HouseholdConcepts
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
  | fundedPension (ceiling : Int)
  | occupationalCapital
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

/-- EStG §§ 40 (3) S. 3, 40a (2): only flat-taxed Minijob wages stay out of the assessment. A deduction is modelled by
lowering `wages`; that does not turn the job into a Minijob. Where the wages were above the Minijob limit before the
deduction and are not above it after, what is left is marked as individually taxed. -/
def keepJobStatus (g g' : CanonGlobal) (i : Nat) : CanonGlobal :=
  let limit := 12 * (if g.year == 2026 then (DeTax26.ypFor 2026).minijobMonat else (DeTax.ypFor g.year).minijobMonat)
  let wagesOf (x : CanonGlobal) := TaxKernel.K.«wages».int (((TaxKernel.K.«adults».arr (hhJ x)).toList).getD i Json.null)
  if limit < wagesOf g && 0 < wagesOf g' && wagesOf g' ≤ limit then
    withHh g' (mapIdx (hhJ g') "adults" i (fun a =>
      (a.setObjVal! TaxKernel.K.«minijobIndividuallyTaxed».name (Json.bool true)).setObjVal!
        TaxKernel.K.«minijobFlatTax».name (Json.bool false)))
  else g'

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

def ordinaryPensionTermination (person : Json) : Bool :=
  let eligibility := person.getObjValD TaxKernel.K.«terminationPaymentQualifiesForRelief».name
  -- EStG §§19(1) Nr.1,24 Nr.1(a),32a: ordinary compensation remains employment income alongside a statutory pension.
  TaxKernel.K.«pension».int person > 0 && (!TaxKernel.K.«age».has person || TaxKernel.K.«age».int person ≥ 18) && TaxKernel.K.«wages».int person ≥ 0 &&
    (TaxKernel.K.«terminationPaymentNoRelief».bool person || eligibility == .null || eligibility == Json.bool false)

/-- The restricted EStG §§9a,24,32a,34 termination-payment assessment
requires one adult and no other relevant concept or coverage facts. -/
def simpleTermination (args : List String) (g : CanonGlobal) (person : Json) (allowOrdinaryPension : Bool := false) : Bool :=
  let h := hhJ g
  (g.year == 2025 || g.year == 2026) && ((TaxKernel.K.«adults».arr h).toList).length == 1 &&
    ((TaxKernel.K.«children».arr h).toList).isEmpty && !(TaxKernel.K.«married».bool h) &&
    ((TaxKernel.K.«age».int person < 65 && TaxKernel.K.«pension».int person == 0) ||
      (allowOrdinaryPension && ordinaryPensionTermination person)) && TaxKernel.K.«wages».int person >= 0 &&
    -- EStG §§9a,24 Nr.1(a),34(1): ordinary business profit does not consume the employee allowance.
    (TaxKernel.K.«selfEmployment».int person <= 0 || TaxKernel.K.«terminationPaymentQualifiesForRelief».bool person) &&
    TaxKernel.K.«progressionIncome».int person == 0 && TaxKernel.K.«deProgressionIncome».int person == 0 &&
    -- EStG §§32d(2) Nr.1, 34(1): qualifying net interest is part of the remaining ordinary income.
    (TaxKernel.K.«tariffInterest».int person == 0 || (TaxKernel.K.«tariffInterest».int person > 0 &&
      TaxKernel.K.«tariffInterestExpenses».int person ≥ 0 && TaxKernel.K.«terminationPaymentQualifiesForRelief».bool person &&
      !(TaxKernel.K.«terminationPaymentNoRelief».bool person))) && !(TaxKernel.K.«voluntaryGkvNoSickPay».bool person) &&
    !(TaxKernel.K.«businessRevenue».has person) &&
    -- EStG §§8(2),19(1) Nr.1,34(1): shares and assessed housing already entered ordinary wages.
    TaxKernel.K.«employerHousingValue».int person >= 0 &&
    !(["retirementLumpSum", "employerPensionContribution",
       "carListPrice", "companyCarListPrice", "farmIncome"].any fun k => num person k != 0) &&
    -- EStG §§20(1) Nr.1,7,32d(1),34(1): ordinary private dividends and bank interest share the separate capital assessment.
    TaxKernel.K.«interest».int h ≥ 0 && TaxKernel.K.«dividends».int h ≥ 0 && TaxKernel.K.«capitalGains».int h == 0 &&
    !(args.contains "--32d6") &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 &&
    g.incomes.isEmpty && g.disposals.isEmpty &&
    !(args.any fun arg => arg.startsWith "--kist=")

private def ordinaryEmploymentScope (args : List String) (g : CanonGlobal) (person : Json) : CanonGlobal :=
  let home := hhJ g
  let eligibility := person.getObjValD TaxKernel.K.«terminationPaymentQualifiesForRelief».name
  -- EStG §§19,20(2),24 Nr.1(a),32d(1),34(1): separately taxed gains do not
  -- establish extraordinary compensation or remove ordinary employment income.
  -- Scope-only view: retain every disposal in the actual assessment and ledger.
  -- Official annual 2025/2026 words and hashes: jobs/owndeb/X-d2dd2cad-law.json.
  let separateDisposals := !g.disposals.isEmpty &&
    g.disposals.all (fun d => DeGlobal.isAbgeltung d && d.gain >= 0)
  if TaxKernel.K.«capitalGains».int home >= 0 && (TaxKernel.K.«capitalGains».int home > 0 || separateDisposals) &&
      (g.disposals.isEmpty || separateDisposals) && !(args.contains "--32d6") &&
      (TaxKernel.K.«terminationPaymentNoRelief».bool person || eligibility == .null || eligibility == Json.bool false)
  then
    let scope := withHh g (TaxKernel.K.«capitalGains».setInt home 0)
    { scope with disposals := [] }
  else g

/-- EStG §§19,24 Nr.1(a),32a: "Eine Abfindung ist in voller Höhe
einkommensteuerpflichtig" (official NRW guidance, effective treatment from
2025; SHA256 410927f3e9a4b05a1be8d41556f2785084145c067f379c50bcd10c5f9523ccc1).
No §34 relief: allow the stated rent/self-employment mix while keeping the
confirmed regular-income contribution assessment separate. Both year keys;
existing §9a allowance is applied once by the employment-income assessment. -/
def ordinaryTerminationSupported (args : List String) (g : CanonGlobal) (person : Json) : Bool :=
  TaxKernel.K.«selfEmployment».int person >= 0 &&
  (!(TaxKernel.K.«voluntaryGkvNoSickPay».bool person) ||
    (TaxKernel.K.«voluntaryGkvAssessedIncomeComplete».bool person &&
     TaxKernel.K.«voluntaryGkvEvenMonthlyIncome».bool person && TaxKernel.K.«voluntaryGkvFundSupplementKnown».bool person)) &&
  -- EStG §§19,24 Nr.1(a),32a: retain car pay and compensation in the
  -- ordinary assessment; §32d(6) does not remove employment income.
  simpleTermination (args.filter (· != "--32d6")) (ordinaryEmploymentScope args g person)
    (setI (setI ((person.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (0 : Int))).setObjVal!
      TaxKernel.K.«voluntaryGkvNoSickPay».name (Json.bool false)) "carListPrice" 0) "companyCarListPrice" 0) (allowOrdinaryPension := true)

/-- EStG §§24 Nr.1(a),32a,34(1),(2) Nr.2: receiving compensation alone
does not establish extraordinary concentration. -/
def isolatedTermination (args : List String) (g : CanonGlobal) (person : Json) : Bool :=
  -- EStG §§24 Nr.1(a),32a,34(1),(2) Nr.2: ordinary professional profit does not establish extraordinary compensation.
  let profit := TaxKernel.K.«selfEmployment».int person
  (profit == 0 || (profit > 0 && TaxKernel.K.«interest».int (hhJ g) == 0 && TaxKernel.K.«dividends».int (hhJ g) == 0)) &&
    simpleTermination args (ordinaryEmploymentScope args g person) (TaxKernel.K.«selfEmployment».setInt person 0) && TaxKernel.K.«terminationPayment».int person > 0 &&
    TaxKernel.K.«rentalIncome».int (hhJ g) == 0 &&
    ["wages", "employeeShareBenefit", "employerHousingValue"].all (fun key => num person key == 0)

/-- EStG §34(1): isolated separately assessed adults keep their own payment.
The model must independently verify that a supplied car does not change PIT. -/
def simpleSeparateTerm (args : List String) (g : CanonGlobal) : Bool :=
  let h := hhJ g
  let persons := (TaxKernel.K.«adults».arr h).toList
  (g.year == 2025 || g.year == 2026) && persons.length == 2 &&
    (!(TaxKernel.K.«married».bool h) || args.contains "--separate") && ((TaxKernel.K.«children».arr h).toList).isEmpty &&
    -- EStG §32d(6): with zero capital income (required below), the application is neutral.
    !(args.any fun arg => arg.startsWith "--kist=") &&
    TaxKernel.K.«interest».int h == 0 && TaxKernel.K.«dividends».int h == 0 && TaxKernel.K.«capitalGains».int h == 0 &&
    TaxKernel.K.«rentalIncome».int h == 0 && TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 &&
    g.incomes.isEmpty && g.disposals.isEmpty && persons.all (fun a =>
      TaxKernel.K.«age».int a < 65 && TaxKernel.K.«wages».int a ≥ 0 && TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 &&
      TaxKernel.K.«progressionIncome».int a == 0 && TaxKernel.K.«deProgressionIncome».int a == 0 && TaxKernel.K.«tariffInterest».int a == 0 &&
      TaxKernel.K.«disabilityDegree».int a == 0 && !(TaxKernel.K.«voluntaryGkvNoSickPay».bool a) && !(TaxKernel.K.«businessRevenue».has a) &&
      (!TaxKernel.K.«companyCarListPrice».has a || a.getObjValD TaxKernel.K.«companyCarListPrice».name == toJson (0 : Int)) &&
      !( ["retirementLumpSum", "employerPensionContribution", "employeeShareBenefit", "employerHousingValue", "farmIncome"].any fun k => num a k != 0))

/-- EStG §§20(2),(9),32d(1),34(1): a gain already assessed at the separate rate
is not an extraordinary employment receipt. One positive, whole-euro private gain,
no other capital receipts, losses, elections or overlapping representations. -/
def separateGainWithCompensation (g : CanonGlobal) (person : Json) : Option Int := do
  let h := hhJ g
  if !(TaxKernel.K.«terminationPaymentQualifiesForRelief».bool person) || TaxKernel.K.«terminationPaymentNoRelief».bool person ||
      TaxKernel.K.«wages».int person != 0 || TaxKernel.K.«selfEmployment».int person < 0 || TaxKernel.K.«interest».int h != 0 || TaxKernel.K.«dividends».int h != 0 then none else
  if g.disposals.isEmpty then
    let amount := TaxKernel.K.«capitalGains».int h
    if amount > 0 && h.getObjValD TaxKernel.K.«capitalGains».name == toJson amount then some amount else none
  else
    let [sale] := g.disposals | none
    let [raw] := (TaxKernel.K.«disposals».arr g.raw).toList | none
    let ordinary := match raw with
      | .obj fields => fields.toList.all (fun field =>
        ["id", "kind", "listed", "proceeds", "cost", "costs", "heldMonths", "acquiredYear", "stakeBp", "person", "deMaxStakeLastFiveYearsBp"].contains field.1)
      | _ => false
    let whole := ["proceeds", "cost", "costs"].all (fun key => (!has raw key || raw.getObjValD key == toJson (num raw key)) && num raw key >= 0)
    -- §17(1): “innerhalb der letzten fünf Jahre … zu mindestens 1 Prozent”.
    let maxStake := if TaxKernel.K.«deMaxStakeLastFiveYearsBp».has raw then TaxKernel.K.«deMaxStakeLastFiveYearsBp».int raw else sale.stakeBp
    if ordinary && whole && TaxKernel.K.«proceeds».has raw && TaxKernel.K.«cost».has raw && TaxKernel.K.«stakeBp».has raw &&
        TaxKernel.K.«capitalGains».int h == 0 && sale.kind == .listedShares && sale.person == 0 && sale.acquiredYear > 2008 &&
        sale.acquiredYear <= g.year && sale.stakeBp >= 0 && maxStake >= sale.stakeBp && maxStake < 100 && sale.gain > 0 then some sale.gain else none

def ordinaryCarWages? (person : Json) : Option Json :=
  let price := num person (if TaxKernel.K.«carListPrice».has person then "carListPrice" else "companyCarListPrice")
  if price == 0 then some person else
  let ordinary := price > 0 &&
    (!(TaxKernel.K.«carListPrice».has person && TaxKernel.K.«companyCarListPrice».has person) || TaxKernel.K.«carListPrice».int person == TaxKernel.K.«companyCarListPrice».int person) &&
    -- EStG §8(2) S.2: 1 % rule applies to all combustion-engine cars (petrol, diesel, combustion).
    ["", "petrol", "diesel", "combustion"].contains (TaxKernel.K.«carFuelType».str person) &&
    (match person with
      | .obj fields => fields.toList.all (fun field => !field.1.startsWith "car" || ["carFuelType", "carListPrice", "companyCarListPrice", "carCommuteKm", "carEmployeeContribution"].contains field.1)
      | _ => false) && TaxKernel.K.«carCommuteKm».int person == 0 && TaxKernel.K.«carEmployeeContribution».int person == 0
  if !ordinary then none else
    let value := DeGlobal.Cover.carBenefit (TaxKernel.K.«carListPrice».setInt person price)
    some (addI (TaxKernel.K.«companyCarListPrice».setInt (setI person TaxKernel.K.«carListPrice».name 0) 0) "wages" value)

def runAct (m : GlobalModel) (args : List String) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :=
  let g := st.g
  let h := hhJ g
  let ai := if r.who == .adult then i else 0
  match a with
  | .occupationalCapital =>
    if g.year != 2025 && g.year != 2026 then
      let taxable := pos (x - pos (102 - pos (TaxKernel.K.«pension».int person)))
      let next := withHh g (TaxKernel.K.«rentalIncome».addInt h taxable)
      { st with g := next, out := st.out ++ delta m args g next .pit r.name r.statute taxable }
    else if (TaxKernel.K.«retirementLumpSumFullyTaxExemptFunded».has person && !TaxKernel.K.«retirementLumpSumFullyTaxExemptFunded».bool person) ||
        TaxKernel.K.«retirementLumpSumSpecialTreatment».bool person then st else
    -- EStG §22 Nr.5 Satz 1: the ordinary payment belongs to its recipient, not to a joint rental pool.
    let next := withHh g (mapIdx h "adults" ai (fun adult => TaxKernel.K.«deOrdinaryOccupationalCapital».setInt adult x))
    { st with g := next, out := st.out ++ delta m args g next .pit r.name r.statute x }
  | .fundedPension ceiling =>
    -- EStG §3 Nr.63: “8 Prozent”; SvEV §1(1) Nr.9: “insgesamt 4 Prozent”.
    if (g.year != 2025 && g.year != 2026) || person.getObjValD TaxKernel.K.«deCurrentServicePensionQualified».name == Json.bool false then st else
    let taxable := pos (x - ceiling * 8 / 100)
    let insurable := pos (x - ceiling * 4 / 100)
    if insurable == 0 then st else
    let next := withHh g (mapIdx h "adults" ai fun adult =>
      TaxKernel.K.«dePensionPayrollOnly».setInt (addI adult TaxKernel.K.«wages».name taxable) (insurable - taxable))
    let before := chargesOf m args g
    let after := chargesOf m args next
    let changes (heads : Heads) (name : String) (base : Int) :=
      deltaCs (after.filter heads.sel) (before.filter heads.sel) name r.statute base
    { st with g := next, out := st.out ++ changes .pit "Einkommensteuer auf laufende Arbeitgeberbeiträge zur bAV" taxable ++
        changes .ssc "Sozialversicherung auf laufende Arbeitgeberbeiträge zur bAV" insurable }
  | .add field hd =>
    let g' := withHh g (if r.who == .child && adultFields.contains field then addTo h 0 field x else addTo h ai field x)
    { st with g := g', out := st.out ++ delta m args g g' hd r.name r.statute x }
  | .deduct =>
    match r.std with
    | some _ => { st with pool := st.pool ++ [(ai, x, r)] }
    | none =>
      let g' := if r.against == deductDefault then withHh g (mapIdx h "adults" ai (fun a => deductFrom a x))
        else deductOn g ai r.against x
      let g' := keepJobStatus g g' ai
      { st with g := g', out := st.out ++ delta m args g g' .pit r.name r.statute x }
  | .flat name rate =>
    let t := bp x rate
    if t == 0 then st else { st with out := st.out ++ [flatCharge .pit name t (statute := r.statute) (base := x)] }
  | .scale name bands mult =>
    let t := bp (bandTax bands x) mult
    if t == 0 then st else { st with out := st.out ++ [flatCharge .pit name t (statute := r.statute) (base := x)] }
  | .spread field n =>
    let n := max 1 n
    -- EStG §§8(2),6(1) Nr.4,34(1) S.2 (2025/2026): ordinary car pay belongs
    -- to the "verbleibende zu versteuernde Einkommen" in both tariff probes.
    -- Only this assessment view is converted; the existing car ledger is retained.
    let carPerson := if r.key.name == TaxKernel.K.«terminationPayment».name && field == "rentalIncome" && n == 5 &&
        (g.year == 2025 || g.year == 2026) && ((TaxKernel.K.«adults».arr h).toList).length == 1 &&
        TaxKernel.K.«terminationPaymentQualifiesForRelief».bool person && !(TaxKernel.K.«terminationPaymentNoRelief».bool person)
      then ordinaryCarWages? person else none
    let g := match carPerson with
      | some adjusted => withHh g (mapIdx h "adults" ai (fun _ => adjusted))
      | none => g
    let h := hhJ g
    let person := carPerson.getD person
    let g' := withHh g (addTo h ai field (x / n))
    let standard := n * (pitOf (chargesOf m args g') - pitOf (chargesOf m args g))
    -- EStG §34(1) sentence 3 and §9a sentence 1 no. 1(a): for an isolated
    -- qualifying payment, offset the negative taxable income before taking
    -- one fifth, after the employee allowance (subject to income). The
    -- restricted path avoids assumptions about other assessment components.
    let separateGain := separateGainWithCompensation g person
    let scope := if separateGain.isSome then withHh { g with disposals := [] } (TaxKernel.K.«capitalGains».setInt h 0) else g
    let simple := r.key.name == TaxKernel.K.«terminationPayment».name && field == "rentalIncome" && n == 5 &&
      simpleTermination args scope person
    let basePit := (m.computeGlobal args g).pit
    let unit := ((arr (basePit.getObjValD TaxKernel.K.«detail».name) TaxKernel.K.«units».name).getD 0 Json.null)
    let remaining := TaxKernel.K.«zvE».int unit
    -- EStG §9a sentence 1 no.1(a): deduct only the allowance unused by wages/shares.
    let baseMember := ((TaxKernel.K.«members».arr unit).toList).getD 0 Json.null
    let unused := pos (DeTax.P.arbeitnehmerPausch - TaxKernel.K.«werbungskosten_19».int baseMember)
    let eligible := pos (x - unused)
    let fifth := (if remaining < 0 then pos (remaining + eligible) else eligible) / 5
    let added := if remaining < 0 then fifth - remaining else fifth
    let target := if remaining < 0 then fifth else remaining + fifth
    let probe := withHh g (addTo h ai field added)
    let probePit := (m.computeGlobal args probe).pit
    let probeUnit := ((arr (probePit.getObjValD TaxKernel.K.«detail».name) TaxKernel.K.«units».name).getD 0 Json.null)
    -- EStG §32d(1),(6): separately taxed interest stays in the baseline;
    -- only the incremental ordinary tariff is multiplied under §34(1).
    let corrected := 5 * (TaxKernel.K.«incomeTax».int probePit - TaxKernel.K.«incomeTax».int basePit)
    -- SolzG §§3(3),4: solidarity on the corrected tariff, not on one fifth.
    -- The official BMF 2025 PAP fixes the 2025 allowance; 2026 uses its own parameters.
    let p26 := DeTax26.ypFor 2026
    let threshold := if g.year == 2026 then p26.soliFreigrenze false else DeTax.P.soliFreigrenze false
    let rate := if g.year == 2026 then p26.soliRate else DeTax.P.soliRate
    let marginal := if g.year == 2026 then p26.soliMilderung else DeTax.P.soliMilderung
    -- SolzG §§3,4: combine tariff and separate-capital solidarity before
    -- cent and ledger rounding, then subtract the baseline solidarity.
    let baseTariff := TaxKernel.K.«tariffTax_32a».int unit
    let sparer := if g.year == 2026 then p26.sparerPausch else DeTax.P.sparerPausch
    let capitalRate := if g.year == 2026 then p26.abgeltungBp else DeTax.P.abgeltungBp
    let capitalTaxCents := (100 * pos (TaxKernel.K.«interest».int h + TaxKernel.K.«dividends».int h + separateGain.getD 0 - sparer) * capitalRate) / 10000
    let soliWithCapital (v : Int) : Int :=
      ((if v > threshold then min (rate * 100 * v) (marginal * 100 * (v - threshold)) else 0) +
        rate * capitalTaxCents) / 1000
    -- SolzG §§3–4: reconcile the rounded disposal increment to the annual ledger
    -- before adding the §34 difference. Do not tax the underlying gain twice.
    let gainLedgerDiff := if g.disposals.isEmpty then 0 else match separateGain with
      | none => 0
      | some gain =>
        let annual := withHh { g with disposals := [], raw := g.raw.setObjVal! TaxKernel.K.«disposals».name (.arr #[]) } (TaxKernel.K.«capitalGains».setInt h gain)
        pitOf (chargesOf m args annual) - pitOf (chargesOf m args g)
    let correctedWithSoli := gainLedgerDiff + corrected + divR .halfUp (soliWithCapital (baseTariff + corrected)) 100 -
      divR .halfUp (soliWithCapital baseTariff) 100
    -- EStG §34(1) S.2: separately assessed co-owners each use their own
    -- remaining zvE; rental income is split equally among adults.
    let nAdults := ((TaxKernel.K.«adults».arr h).toList).length
    let singleRental := if nAdults ≥ 2 then TaxKernel.K.«rentalIncome».int h / nAdults else TaxKernel.K.«rentalIncome».int h
    let singleH := setI (h.setObjVal! TaxKernel.K.«adults».name (Json.arr #[person])) "rentalIncome" singleRental
    let singleG := withHh g singleH
    let singleBase := (m.computeGlobal args singleG).pit
    let singleUnit := ((arr (singleBase.getObjValD TaxKernel.K.«detail».name) TaxKernel.K.«units».name).getD 0 Json.null)
    let singleRemaining := TaxKernel.K.«zvE».int singleUnit
    let singleMember := (((TaxKernel.K.«members».arr singleUnit).toList).getD 0 Json.null)
    let unusedAllowance := pos (DeTax.P.arbeitnehmerPausch - TaxKernel.K.«werbungskosten_19».int singleMember)
    let eligible := pos (x - unusedAllowance)
    let singleFifth := (if singleRemaining < 0 then pos (singleRemaining + eligible) else eligible) / 5
    let added := if singleRemaining < 0 then singleFifth - singleRemaining else singleFifth
    let singleTarget := if singleRemaining < 0 then singleFifth else singleRemaining + singleFifth
    let singleProbe := withHh singleG (addTo singleH 0 "rentalIncome" added)
    let singlePit := (m.computeGlobal args singleProbe).pit
    let singleProbeUnit := ((arr (singlePit.getObjValD TaxKernel.K.«detail».name) TaxKernel.K.«units».name).getD 0 Json.null)
    let singleCorrected := 5 * (TaxKernel.K.«incomeTax».int singlePit - TaxKernel.K.«incomeTax».int singleBase)
    -- SolzG §§3,4: compare full assessed tariff including ordinary income.
    let singleBaseTax := TaxKernel.K.«incomeTax».int singleBase
    let singleSoli (v : Int) : Int := if v > threshold then
      min (rate * 100 * v) (marginal * 100 * (v - threshold)) / 1000 else 0
    let singleTotal := singleCorrected + divR .halfUp (singleSoli (singleBaseTax + singleCorrected)) 100 -
      divR .halfUp (singleSoli singleBaseTax) 100
    let carNeutral := pitOf (chargesOf m args singleG) == jsonIncomeTax singleBase &&
      pitOf (chargesOf m args singleProbe) == jsonIncomeTax singlePit
    -- EStG §§19,24,32a: if §34 relief is confirmed inapplicable, the
    -- ordinary tariff applies; §9a supplies the remaining wage allowance.
    let eligibility := person.getObjValD TaxKernel.K.«terminationPaymentQualifiesForRelief».name
    -- EStG §§19,24 Nr.1(a): compensation is taxable at ordinary tariff;
    -- absent relief flag = no relief = same as explicit false.
    let ordinary := r.key.name == TaxKernel.K.«terminationPayment».name && (TaxKernel.K.«terminationPaymentNoRelief».bool person ||
      (((TaxKernel.K.«adults».arr h).toList).length == 1 && eligibility != Json.bool true) ||
      (isolatedTermination args g person && eligibility != Json.bool true))
    -- EStG §§19,24,9a: add gross taxable compensation to employment income;
    -- its own assessment supplies the unused allowance and keeps regular SSC unchanged.
    let ordinaryG := withHh g (mapIdx h "adults" ai (fun a =>
      TaxKernel.K.«deOrdinaryTerminationIncome».setInt a (TaxKernel.K.«deOrdinaryTerminationIncome».int a + x)))
    let ordinaryTax := pitOf (chargesOf m args ordinaryG) - pitOf (chargesOf m args g)
    -- EStG §34(1) S.2: separately assessed co-owners with shared rental
    -- income use each person's own zvE; accept when only rentalIncome differs.
    let separateRentalOk := simpleSeparateTerm args g ||
      (TaxKernel.K.«rentalIncome».int h != 0 && simpleSeparateTerm args (withHh g (TaxKernel.K.«rentalIncome».setInt h 0)))
    let separate := r.key.name == TaxKernel.K.«terminationPayment».name && field == "rentalIncome" && n == 5 &&
      separateRentalOk && TaxKernel.K.«zvE».int singleProbeUnit == singleTarget && carNeutral
    let t := if ordinary then (if ordinaryTerminationSupported args g person then ordinaryTax else 0)
      else if separate then singleTotal
      else if simple && TaxKernel.K.«zvE».int probeUnit == target then correctedWithSoli
      else standard
    let name := if ordinary then "Entlassungsentschädigung ohne Tarifermäßigung" else r.name
    let statute := if ordinary then "EStG §§9a,19,24 Nr.1,32a: ordentlicher Tarif ohne §34-Ermäßigung" else r.statute
    -- EStG §§19,24,32a: later ordinary benefits include this compensation,
    -- including where this increment itself is below the tariff allowance.
    let nextG := if ordinary && ordinaryTerminationSupported args g person then ordinaryG else st.g
    if t == 0 then { st with g := nextG }
    else { st with g := nextG, out := st.out ++ [flatCharge .pit name t (statute := statute) (base := x)] }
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
    if g.year == 2026 then
      -- EStG §§ 26 (1)-(2), 26a (1), 24b (3), 31 S. 4, 32 (6) S. 1; SGB XI § 55 (3); RBStV § 2 (1):
      -- In 2026, married separate assessment is applied directly in Y2026/PitLine.lean (`pitLine26` passes
      -- `--separate` to DeTax26) on the single household dwelling, preserving both parents' child status,
      -- half child allowances, no § 24b relief, and one Rundfunkbeitrag per dwelling.
      st
    else
      match (TaxKernel.K.«adults».arr h).toList with
      | a0 :: a1 :: _ =>
        let g1 := withHh g ((h.setObjVal! TaxKernel.K.«adults».name (Json.arr #[a0])).setObjVal! TaxKernel.K.«married».name (Json.bool false))
        let g2 := soloLine g a1
        { st with out := st.out ++ deltaCs (chargesOf m args g1 ++ chargesOf m args g2) (chargesOf m args g) r.name r.statute x }
      | _ => st
  | .levy o br lv name rate =>
    -- EStG §40a(2): the flat wage tax follows the existing equal-monthly-pay
    -- convention; round monthly to cents and the annual charge to euros.
    let t := if r.key.name == TaxKernel.K.«minijobFlatTax».name then
      DeGlobal.Social.minijobAmount { name := name, sched := Schedule.flat rate } x
      else bp x rate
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

/-- EStG §§2(2),26b,34(1) sentence 3: this input is current assessable net income,
not a gross business deficit, a restricted partnership loss or a loss carryforward. -/
def plainCompensationPeople (persons : List Json) (allowZeroCar : Bool := false) : Bool :=
  persons.all (fun person =>
    let ordinary := match person with
      | .obj fields => fields.toList.all (fun field =>
        ["id", "age", "wages", "selfEmployment", "pension", "terminationPayment",
         "terminationPaymentNoRelief", "terminationPaymentQualifiesForRelief", "deCurrentTradeLossFullyDeductible"].contains field.1 ||
          (allowZeroCar && ["carListPrice", "companyCarListPrice"].contains field.1 && field.2 == toJson (0 : Int)))
      | _ => false
    ordinary && TaxKernel.K.«wages».int person == 0 && TaxKernel.K.«selfEmployment».int person <= 0 &&
      (TaxKernel.K.«selfEmployment».int person == 0 || !TaxKernel.K.«deCurrentTradeLossFullyDeductible».has person || TaxKernel.K.«deCurrentTradeLossFullyDeductible».bool person))

def jointCurrentLoss (h : Json) : Bool :=
  let persons := (TaxKernel.K.«adults».arr h).toList
  persons.any (fun person => TaxKernel.K.«selfEmployment».int person < 0) && plainCompensationPeople persons

/-- EStG §§8(2),19,26b,34: use the same remuneration in the joint compensation comparison. -/
def jointCarAssessment (g : CanonGlobal) : CanonGlobal :=
  let h := hhJ g
  let persons := (TaxKernel.K.«adults».arr h).toList
  if !(TaxKernel.K.«married».bool h) || persons.length != 2 then g else
  match persons.mapM ordinaryCarWages? with
  | some adjusted => if adjusted == persons then g else withHh g (h.setObjVal! TaxKernel.K.«adults».name (.arr adjusted.toArray))
  | none => g

def jointTerminationScope (args : List String) (g : CanonGlobal) : Bool :=
  let g := jointCarAssessment g
  let h := hhJ g
  let scopeAdults := if jointCurrentLoss h then ((TaxKernel.K.«adults».arr h).toList).map (fun person => TaxKernel.K.«selfEmployment».setInt person 0)
    else (TaxKernel.K.«adults».arr h).toList
  let ordinaryScope := (h.setObjVal! TaxKernel.K.«married».name (Json.bool false)).setObjVal! TaxKernel.K.«adults».name (.arr scopeAdults.toArray)
  TaxKernel.K.«married».bool h && !(args.contains "--separate") && TaxKernel.K.«assessmentUnit».str h != "separate" &&
    simpleSeparateTerm args (withHh g ordinaryScope) &&
    ((TaxKernel.K.«adults».arr h).toList).all (fun person => TaxKernel.K.«terminationPayment».int person >= 0 && TaxKernel.K.«carListPrice».int person == 0)

/-- EStG §34(1),(2) Nr.2: relief requires extraordinary compensation, including
concentration of income; receipt of a termination payment alone does not establish it. -/
def jointTerminationRelief (person : Json) : Bool :=
  TaxKernel.K.«terminationPaymentQualifiesForRelief».bool person && !(TaxKernel.K.«terminationPaymentNoRelief».bool person)

/-- EStG §§26b,34(1) sentences 1–3: "auf alle im Veranlagungszeitraum
bezogenen außerordentlichen Einkünfte"; spouses' income "zusammengerechnet".
BMF LStH2025 official §§26b/34, SHA256 6bbbb55207f54bea1ae1eac4d71bf9bbdde6b24876e288ff19471761297c8ced /
f8a17b9f2d616de7e3286fcc23391b6499c36ffe05e8929e2d780da291a71c94.
One joint compensation assessment; §9a uses each adult's remaining allowance,
§10c is already in the baseline; §32a(5) and SolzG §§3–4 use joint parameters.
Both 2025 and 2026 reuse their existing statutory tariff and surcharge figures. -/
def jointTermination (m : GlobalModel) (args : List String) (st : St) (r : Rule) : Option (List Charge) :=
  if r.key.name != TaxKernel.K.«terminationPayment».name then none else
  let g := jointCarAssessment st.g
  let h := hhJ g
  let persons := (TaxKernel.K.«adults».arr h).toList
  if !(persons.any (fun person => num person r.key > 0)) ||
      !(jointTerminationScope args g) then none else
  let ordinaryGross := isum (persons.map (fun person => if jointTerminationRelief person then 0 else num person r.key))
  let ordinaryH := if ordinaryGross == 0 then h else h.setObjVal! TaxKernel.K.«adults».name (Json.arr (persons.map (fun person =>
    if jointTerminationRelief person then person else TaxKernel.K.«deOrdinaryTerminationIncome».addInt person (num person r.key))).toArray)
  let ordinaryG := withHh g ordinaryH
  let assessed := m.computeGlobal args ordinaryG
  let base := assessed.pit
  let units := arr (base.getObjValD TaxKernel.K.«detail».name) TaxKernel.K.«units».name
  let unit := units.getD 0 Json.null
  let members := (TaxKernel.K.«members».arr unit).toList
  if units.length != 1 || !(TaxKernel.K.«joint».bool unit) || members.length != persons.length then none else
  let ordinaryCharges := if ordinaryGross == 0 then [] else Id.run do
    let initial := m.computeGlobal args g
    let tax := TaxKernel.K.«incomeTax».int base - TaxKernel.K.«incomeTax».int initial.pit
    let soli := pitOf assessed.charges - pitOf initial.charges - tax
    return (if tax == 0 then [] else [flatCharge .pit "Entlassungsentschädigung ohne Tarifermäßigung" tax
      (statute := "EStG §§19,24 Nr.1(a),26b,32a(5)") (base := ordinaryGross)]) ++
      (if soli == 0 then [] else [flatCharge .pit "Solidaritätszuschlag auf Entlassungsentschädigung" soli
        (statute := "SolzG §§3,4") (base := tax)])
  let gross := isum (persons.map (fun person => if jointTerminationRelief person then num person r.key else 0))
  if gross == 0 then some ordinaryCharges else
  -- §9a sentence 1 no.1(a), sentence 2: "1 230 Euro", limited to income;
  -- only the unused amount reduces each adult's eligible compensation.
  let eligible := isum ((persons.zip members).map (fun (a, b) =>
    if jointTerminationRelief a then
      pos (TaxKernel.K.«terminationPayment».int a - pos (DeTax.P.arbeitnehmerPausch - TaxKernel.K.«werbungskosten_19».int b)) else 0))
  let remaining := TaxKernel.K.«zvE».int unit
  let fifth := (if remaining < 0 then pos (remaining + eligible) else eligible) / 5
  let added := if remaining < 0 then fifth - remaining else fifth
  let target := if remaining < 0 then fifth else remaining + fifth
  let probe := (m.computeGlobal args (withHh g (TaxKernel.K.«rentalIncome».addInt ordinaryH added))).pit
  let probeUnit := (arr (probe.getObjValD TaxKernel.K.«detail».name) TaxKernel.K.«units».name).getD 0 Json.null
  if TaxKernel.K.«zvE».int probeUnit != target then none else
  let baseTax := TaxKernel.K.«incomeTax».int base
  let extraTax := 5 * (TaxKernel.K.«incomeTax».int probe - baseTax)
  let p26 := DeTax26.ypFor 2026
  let threshold := if g.year == 2026 then p26.soliFreigrenze true else DeTax.P.soliFreigrenze true
  let rate := if g.year == 2026 then p26.soliRate else DeTax.P.soliRate
  let marginal := if g.year == 2026 then p26.soliMilderung else DeTax.P.soliMilderung
  -- SolzG §§3–4: compute surcharge on the full joint assessed income tax.
  let soli (v : Int) := if v > threshold then
    min (rate * 100 * v) (marginal * 100 * (v - threshold)) / 1000 else 0
  let due := extraTax + divR .halfUp (soli (baseTax + extraTax)) 100 - divR .halfUp (soli baseTax) 100
  some (ordinaryCharges ++ (if due == 0 then [] else [flatCharge .pit r.name due (statute := r.statute ++ "; EStG §26b: gemeinsame Einkünfte") (base := gross)]))

/-- EStG §§2(2),19,24 Nr.1(a),26a,32a,34: a current deductible loss belongs to its
recipient in a separate assessment. Ordinary compensation is taxable employment income;
the one-fifth comparison requires qualified extraordinary compensation. -/
def separateCompensationScope (args : List String) (g : CanonGlobal) : Bool :=
  let home := hhJ g
  let persons := (TaxKernel.K.«adults».arr home).toList
  let stripped := (home.setObjVal! TaxKernel.K.«married».name (.bool false)).setObjVal! TaxKernel.K.«adults».name
    (.arr ((persons.map (fun person => TaxKernel.K.«selfEmployment».setInt person 0)).toArray))
  (!TaxKernel.K.«married».bool home || args.contains "--separate" || TaxKernel.K.«assessmentUnit».str home == "separate") &&
    -- EStG §§19,24 Nr.1(a),26a(1),32a,34: each recipient's own eligibility governs, also without a loss.
    plainCompensationPeople persons true && persons.all (fun person => TaxKernel.K.«terminationPayment».int person >= 0) &&
    simpleSeparateTerm args (withHh g stripped)

def ordinarySeparateAssessment (year : Int) (args : List String) (home : Json) : Option (Json × Int) := do
  guard ((year == 2025 || year == 2026) && (!TaxKernel.K.«married».bool home || args.contains "--separate"))
  guard (!(args.contains "--gettsim-compat" || args.contains "--g-tariff"))
  let .obj fields := home | none
  guard (fields.toList.all fun (key, value) => ["id", "year", "married", "adults", "dividends", "interest", "rentalIncome"].contains key ||
    (key == "assessmentUnit" && value == .str "separate") ||
    value == .null || value == toJson (0 : Int) || value == .bool false || value == .arr #[])
  let persons := (TaxKernel.K.«adults».arr home).toList
  let rent := TaxKernel.K.«rentalIncome».int home
  guard (rent ≥ 0)
  guard (persons.length == 2 && plainCompensationPeople persons true && TaxKernel.K.«dividends».int home ≥ 0 && TaxKernel.K.«interest».int home ≥ 0)
  guard (persons.all fun person => ((18 ≤ TaxKernel.K.«age».int person && TaxKernel.K.«age».int person < 65) ||
    (rent > 0 && TaxKernel.K.«terminationPayment».int person == 0 && !TaxKernel.K.«age».has person)) && TaxKernel.K.«selfEmployment».int person == 0 &&
    TaxKernel.K.«pension».int person == 0 && TaxKernel.K.«terminationPayment».int person ≥ 0 && !TaxKernel.K.«terminationPaymentQualifiesForRelief».bool person)
  let gross := (persons.map (fun person => TaxKernel.K.«terminationPayment».int person)).sum
  guard (gross > 0)
  -- EStG §§19,21,24 Nr.1(a),25(1),32a: each recipient keeps their own compensation and existing share of rent.
  return (home.setObjVal! TaxKernel.K.«adults».name (.arr (persons.map fun person =>
    TaxKernel.K.«deOrdinaryTerminationIncome».setInt person (TaxKernel.K.«terminationPayment».int person)).toArray), gross)

def separateCompensation (m : GlobalModel) (args : List String) (g : CanonGlobal) (r : Rule) : Option (List Charge) :=
  if r.key.name != TaxKernel.K.«terminationPayment».name then none else
  if let some (assessed, gross) := if g.incomes.isEmpty && g.disposals.isEmpty then
      ordinarySeparateAssessment g.year args (hhJ g) else none then
    some (delta m args g (withHh g assessed) .pit "Entlassungsentschädigung ohne Tarifermäßigung"
      "EStG §§9a,19,20,24 Nr.1(a),32a,32d: Einzelveranlagung" gross)
  else if !separateCompensationScope args g then none else
  let home := hhJ g
  some (((TaxKernel.K.«adults».arr home).toList).flatMap fun person =>
    let amount := num person r.key
    if amount == 0 then [] else
    let single := (home.setObjVal! TaxKernel.K.«married».name (.bool false)).setObjVal! TaxKernel.K.«adults».name (.arr #[person])
    let base := withHh g single
    if jointTerminationRelief person then
      (runAct m args r 0 person amount { g := base } (.spread TaxKernel.K.«rentalIncome» 5)).out
    else
      let assessed := withHh base (mapIdx single "adults" 0 (fun adult => TaxKernel.K.«deOrdinaryTerminationIncome».addInt adult amount))
      delta m args base assessed .pit "Entlassungsentschädigung ohne Tarifermäßigung"
        "EStG §§2(2),9a,19,24 Nr.1(a),32a: Einzelveranlagung" amount)

def runRule (m : GlobalModel) (args : List String) (h0 : Json) (st : St) (r : Rule) : St :=
  if let some cs := separateCompensation m args st.g r then { st with out := st.out ++ cs } else
  match jointTermination m args st r with
  | some cs => { st with out := st.out ++ cs }
  | none => (people r h0).foldl (fun st (i, p) =>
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
      let g' := keepJobStatus st.g g' i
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
    families := m.families ++ [family m rs ds],
    unsupported := fun args g => m.unsupported args g ++
      (if (g.year == 2025 || g.year == 2026) && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun person =>
          TaxKernel.K.«retirementLumpSum».int person > 0 && !TaxKernel.K.«retirementLumpSumFullyTaxExemptFunded».has person &&
          !TaxKernel.K.«retirementLumpSumSpecialTreatment».bool person) then
        ["Occupational capital: ordinary contract and entirely tax-exempt contributions assumed; confirm the provider's funding classification"] else []) ++
      (if (g.year == 2025 || g.year == 2026) && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun person =>
          TaxKernel.K.«retirementLumpSum».int person > 0 && ((TaxKernel.K.«retirementLumpSumFullyTaxExemptFunded».has person &&
          !TaxKernel.K.«retirementLumpSumFullyTaxExemptFunded».bool person) || TaxKernel.K.«retirementLumpSumSpecialTreatment».bool person)) then
        ["Occupational capital tax undetermined: mixed or nonqualifying funding, transferred benefits or special settlement need a separate provider classification"] else []) ++
      (if (g.year == 2025 || g.year == 2026) && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun person =>
          TaxKernel.K.«employerPensionContribution».int person > 0 && person.getObjValD TaxKernel.K.«deCurrentServicePensionQualified».name != Json.bool true) then
        ["Employer pension funding: assumes eligible current-service funding from first employment unless explicitly denied; nonqualifying plans, catch-up, termination and elections not determined"] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun person => TaxKernel.K.«terminationPayment».int person > 0 &&
          (separateGainWithCompensation g person).isSome) && ((TaxKernel.K.«disposals».arr g.raw).toList).any (fun sale => !TaxKernel.K.«deMaxStakeLastFiveYearsBp».has sale) then
        ["Private share gain with compensation: stated stake used for the five-year §17 test; prior material holdings not determined"] else []) ++
      (if TaxKernel.K.«married».bool (hhJ g) && !(args.contains "--separate") && TaxKernel.K.«assessmentUnit».str (hhJ g) != "separate" &&
          ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«terminationPayment».int a > 0) &&
          ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«selfEmployment».int a < 0) then
        if !(jointTerminationScope args g) then ["Joint compensation with a business loss: current offset or eligible joint assessment not determined"]
        else if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«selfEmployment».int a < 0 && !TaxKernel.K.«deCurrentTradeLossFullyDeductible».has a) then
          ["Joint compensation: selfEmployment is treated as currently deductible net income; restricted losses and carryforwards not determined"] else [] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun person => isolatedTermination args g person &&
          !(TaxKernel.K.«terminationPaymentNoRelief».bool person) &&
          !([Json.bool true, Json.bool false].contains (person.getObjValD TaxKernel.K.«terminationPaymentQualifiesForRelief».name))) then
        ["Single assessment uses the ordinary tariff: extraordinary compensation and concentration under EStG §34 have not been confirmed"] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).length == 1 && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun person =>
          TaxKernel.K.«terminationPayment».int person > 0 && TaxKernel.K.«terminationPaymentNoRelief».bool person && TaxKernel.K.«terminationPaymentQualifiesForRelief».bool person) then
        ["Conflicting single termination-payment eligibility facts: preferential treatment not applied"] else []) ++
      (if jointTerminationScope args g && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«terminationPayment».int a > 0 &&
          !(TaxKernel.K.«terminationPaymentNoRelief».bool a) && !([Json.bool true, Json.bool false].contains (a.getObjValD TaxKernel.K.«terminationPaymentQualifiesForRelief».name))) then
        ["Joint assessment uses the ordinary tariff: extraordinary compensation and concentration under EStG §34 have not been confirmed"] else []) ++
      (if jointTerminationScope args g && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«terminationPayment».int a > 0 &&
          TaxKernel.K.«terminationPaymentNoRelief».bool a && TaxKernel.K.«terminationPaymentQualifiesForRelief».bool a) then
        ["Conflicting joint termination-payment eligibility facts: ordinary tariff used"] else []) ++
      (if separateCompensationScope args g && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun person => TaxKernel.K.«terminationPayment».int person > 0 &&
          !(TaxKernel.K.«terminationPaymentNoRelief».bool person) && !([Json.bool true, Json.bool false].contains (person.getObjValD TaxKernel.K.«terminationPaymentQualifiesForRelief».name))) then
        ["Separate compensation: ordinary tariff for the recipient whose extraordinary eligibility is not confirmed"] else []) ++
      (if separateCompensationScope args g && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun person => TaxKernel.K.«terminationPayment».int person > 0 &&
          TaxKernel.K.«terminationPaymentNoRelief».bool person && TaxKernel.K.«terminationPaymentQualifiesForRelief».bool person) then
        ["Conflicting separate termination-payment eligibility facts: ordinary tariff used for this recipient"] else []) ++
      (if separateCompensationScope args g && jointCurrentLoss (hhJ g) then
        ["Separate compensation: selfEmployment is current deductible net income, not a restricted loss or carryforward"] else []) ++
      (if !(jointTerminationScope args g) && ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => (TaxKernel.K.«terminationPaymentNoRelief».bool a ||
          (((TaxKernel.K.«adults».arr (hhJ g)).toList).length == 1 && a.getObjValD TaxKernel.K.«terminationPaymentQualifiesForRelief».name == Json.bool false)) &&
          TaxKernel.K.«terminationPayment».int a > 0 && !(ordinaryTerminationSupported args g a)) && !separateCompensationScope args g then
        ["Ordinary termination-payment assessment not determined for the supplied income, coverage or household mix"] else []) ++
      (if ((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a => TaxKernel.K.«carListPrice».has a && TaxKernel.K.«companyCarListPrice».has a &&
          TaxKernel.K.«carListPrice».int a != TaxKernel.K.«companyCarListPrice».int a) then
        ["Conflicting car list-price aliases: carListPrice used; multiple cars not determined"] else []) }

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
    -- f29 correction (2026-11-26): no rewrite when the base model reads no transfer of the line (flat line without
    -- `schema`): the rewritten list was taxed against nothing. Same change in cover/CXH/bin/engine.lean.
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

end DeGlobal.HouseholdConcepts

namespace DeGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Germany (gesetze-im-internet.de; EStG, SvEV) -/

/-! model review, 2 Dec 2026. Income stated on a child under the ordinary income keys `dividends`, `interest` or
`unearnedIncome` (before: read by no rule, so the income was untaxed; only `childInvestmentIncome` was read). One rule
set per child: the first of the three keys present leads and takes the child's whole investment income. -/
def kidKeys : List String := ["dividends", "interest", "unearnedIncome"]
def kidLead (c : Json) (k : String) : Bool := (kidKeys.find? (fun q => has c q)) == some k
def kidDiv (c : Json) : Int := max 0 (TaxKernel.K.«dividends».int c)
def kidOrd (c : Json) : Int := max 0 (TaxKernel.K.«interest».int c) + max 0 (TaxKernel.K.«unearnedIncome».int c)
def kidAll (c : Json) : Int := kidDiv c + kidOrd c
def kidRulesFor (k : TaxKernel.InputKey) : List Rule := [
  { key := k, who := .child, name := "Kapitalerträge des Kindes (eigene Veranlagung)",
    statute := "EStG §§ 1 (1), 20 (1) Nr. 1, 7, 32d (1), (6) (das Kind ist selbst steuerpflichtig; keine Zurechnung bei den Eltern); § 20 (9) (Sparer-Pauschbetrag 1.000 EUR); AO § 39",
    taxable := fun c _ => if kidLead c k.name && (true) then kidAll c else 0, acts := [.own interestDividendsSplitKey] } ]
def kidRules : List Rule := kidRulesFor TaxKernel.K.«dividends» ++ kidRulesFor TaxKernel.K.«interest» ++ kidRulesFor TaxKernel.K.«unearnedIncome»

def deRules (bbg minijobLimit : Int) : List Rule := kidRules ++ [
  -- model review, 2 Dec 2026 (X-b0ade94e). EStG § 3 Nr. 21 (in force 1.1.2026; gesetze-im-internet.de): "Einnahmen aus
  -- nichtselbständiger Arbeit nach § 19 Absatz 1 Satz 1 Nummer 1 bis zu einer Höhe von insgesamt 24 000 Euro im Jahr, soweit
  -- die Einnahmen für vom Steuerpflichtigen ab dem Folgemonat nach Erreichen der Regelaltersgrenze gemäß § 35 Satz 2 oder
  -- § 235 SGB VI erbrachte Leistungen zufließen und der Arbeitgeber für diese Leistungen Beiträge nach ... § 172 Absatz 1
  -- ... SGB VI zu entrichten hat". Read: an employee aged 67 or more (the limit, 66 years and 2-4 months for those born
  -- 1959-60, was reached before the year), wages above the Minijob limit (a Minijob pays the flat § 172 (3) contribution, not
  -- § 172 (1)). Income tax only; contributions are unchanged. 2026 only (the 2026 list is the one with bbg 101400).
  { key := TaxKernel.K.«wages», who := .adult, name := "Aktivrente: steuerfreier Arbeitslohn nach Erreichen der Regelaltersgrenze",
    statute := "EStG § 3 Nr. 21 (ab 1.1.2026: Arbeitslohn bis 24 000 Euro im Jahr für Leistungen nach Erreichen der Regelaltersgrenze, wenn der Arbeitgeber Beiträge nach § 172 Abs. 1 SGB VI entrichtet)",
    taxable := fun a _ => if bbg == 101400 && TaxKernel.K.«age».int a ≥ 67 && TaxKernel.K.«wages».int a > minijobLimit then min (TaxKernel.K.«wages».int a) 24000 else 0,
    acts := [.deduct], against := ["wages"] },
  { key := TaxKernel.K.«assessmentUnit», who := .household, name := "Einzelveranlagung von Ehegatten",
    statute := if bbg == 101400 then
      "EStG §§ 26 (1)-(2), 26a (1), 24b (3), 31 S. 4, 32 (6) S. 1 (Einzelveranlagung von Ehegatten: Grundtarif § 32a (1), halbe Kinderfreibeträge, kein Entlastungsbetrag für Alleinerziehende); SGB XI § 55 (3) (Elterneigenschaft für beide Ehegatten); RBStV § 2 (1) (ein Rundfunkbeitrag je Wohnung)"
    else
      "EStG § 26 (1) und (2) (Ehegatten wählen zwischen Einzelveranlagung und Zusammenveranlagung), § 26a (1) (Einzelveranlagung: jedem Ehegatten sind die von ihm bezogenen Einkünfte zuzurechnen; Grundtarif, § 32a (1)); die Kinder dem ersten Ehegatten zugeordnet",
    taxable := fun h _ => if TaxKernel.K.«assessmentUnit».str h == "separate" && TaxKernel.K.«married».bool h then 1 else 0,
    acts := [.separate] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Gewinn aus Gewerbebetrieb oder selbständiger Arbeit",
    statute := "EStG § 4 (3) (Überschuss der Betriebseinnahmen über die Betriebsausgaben), §§ 15, 18; Kleinunternehmerregelung UStG § 19 betrifft nur die Umsatzsteuer",
    taxable := fun a _ => let r := TaxKernel.K.«businessRevenue».int a; r - TaxKernel.K.«businessCosts».int a, acts := [.add TaxKernel.K.«selfEmployment» .pit] },  -- EStG §2(3): Verlustausgleich (losses offset other income for PIT); SGB IV §14: social floor in Assess.lean
  -- EStG §34(1) sentence 2: taxable share remuneration enters remaining income first.
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Lohnsteuer und Beiträge auf Vermögensbeteiligungen",
    statute := "EStG § 19 (1), § 3 Nr. 39 (Vermögensbeteiligungen allen Beschäftigten angeboten: 2.000 EUR im Jahr steuer- und beitragsfrei, SvEV § 1 (1) Nr. 1)",
    taxable := fun a _ => let x := TaxKernel.K.«employeeShareBenefit».int a; if TaxKernel.K.«employeeShareScheme».bool a then pos (x - 2000) else x,
    acts := [.add TaxKernel.K.«wages» .income] },
  -- EStG §34(1) Satz 2: assess ordinary noncash pay before comparing the remaining taxable income.
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Wohnung vom Arbeitgeber (Sachbezug)",
    statute := "EStG § 8 (2) S. 1 (ortsübliche Miete); SvEV § 2 (4) (Wohnung mit dem ortsüblichen Mietpreis)",
    taxable := fun a _ => TaxKernel.K.«employerHousingValue».int a, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Einkommensteuer auf Entlassungsentschädigung (Fünftelregelung)",
    statute := "EStG §§ 19, 24 Nr. 1 a, 34 (1) (außerordentliche Einkünfte: das Fünffache der Steuer auf ein Fünftel); keine Beiträge (Abfindung für den Verlust des Arbeitsplatzes ist kein Arbeitsentgelt, SGB IV § 14)",
    taxable := fun a _ => TaxKernel.K.«terminationPayment».int a, acts := [.spread TaxKernel.K.«rentalIncome» 5] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Einkommensteuer auf Kapitalauszahlung der betrieblichen Altersversorgung",
    statute := "EStG § 22 Nr. 5 S. 1 (Leistungen aus Pensionsfonds, Pensionskassen und Direktversicherungen aus steuerfreien Beiträgen sind voll steuerpflichtig), § 9a S. 1 Nr. 3 (Werbungskosten-Pauschbetrag 102 EUR)",
    taxable := fun a _ => pos (TaxKernel.K.«retirementLumpSum».int a), acts := [.occupationalCapital] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Laufender Arbeitgeberbeitrag zur kapitalgedeckten betrieblichen Altersversorgung",
    statute := "EStG §3 Nr.63 Satz 1; SvEV §1 Abs.1 Satz 1 Nr.9: laufende Beiträge aus dem ersten Dienstverhältnis",
    taxable := fun a _ => pos (TaxKernel.K.«employerPensionContribution».int a), acts := [.fundedPension bbg] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Dienstwagen (geldwerter Vorteil)",
    statute := "EStG § 8 (2) S. 2-5, § 6 (1) Nr. 4 S. 2 (1 % des Listenpreises im Monat, 0,03 % je km; Elektro- und Hybridfahrzeuge ein Viertel oder die Hälfte); SvEV § 1",
    -- EStG §8(2): a single car represented by two field names is valued once.
    taxable := fun a _ => if TaxKernel.K.«carListPrice».has a then 0 else TaxKernel.K.«companyCarListPrice».int a, acts := [.alias TaxKernel.K.«carListPrice»] },
  { key := TaxKernel.K.«minijobFlatTax», who := .adult, name := "Einheitliche Pauschsteuer bei geringfügiger Beschäftigung",
    statute := "EStG §40a(2), §40(3): gewählte einheitliche Pauschsteuer einschließlich Solidaritätszuschlag und Kirchensteuer, vom Arbeitgeber getragen",
    taxable := fun a h =>
      -- EStG §§8(2),40a(2); SGB IV §§8,14: the same car-inclusive pay sets eligibility and the tax base.
      let car := if !TaxKernel.K.«carListPrice».has a && TaxKernel.K.«companyCarListPrice».has a then
        TaxKernel.K.«carListPrice».setInt a (TaxKernel.K.«companyCarListPrice».int a) else a
      let remuneration := TaxKernel.K.«wages».int a + DeGlobal.Cover.carBenefit car
      let y := TaxKernel.K.«year».int h
      if TaxKernel.K.«minijobFlatTax».bool a && (y == 0 || y == 2025 || y == 2026) && 0 < remuneration && remuneration ≤ minijobLimit then remuneration else 0,
    acts := [.levy .pit .employer .central "Einheitliche Pauschsteuer" 200] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Einkommensteuer auf Einkünfte aus Land- und Forstwirtschaft",
    statute := "EStG § 13 (1), (3) S. 1-3 (Freibetrag 900 EUR, wenn die Summe der Einkünfte 30.700 EUR nicht übersteigt; bei Zusammenveranlagung verdoppelt auf 1.800 EUR und 61.400 EUR); Alterssicherung der Landwirte gesondert",
    taxable := fun a h =>
      let x := TaxKernel.K.«farmIncome».int a
      let ads := (TaxKernel.K.«adults».arr h).toList
      let joint := TaxKernel.K.«married».bool h && ads.length ≥ 2 && TaxKernel.K.«assessmentUnit».str h != "separate"
      let aEink := fun b => pos (TaxKernel.K.«wages».int b - 1230) + TaxKernel.K.«selfEmployment».int b + pos (TaxKernel.K.«pension».int b - 102) + TaxKernel.K.«farmIncome».int b
      if joint then
        let sumE := isum (ads.map aEink) + TaxKernel.K.«rentalIncome».int h
        let isSecond := ads.length ≥ 2 && a == ads.getD 1 Json.null
        let used0 := if isSecond then min 1800 (pos (TaxKernel.K.«farmIncome».int (ads.getD 0 Json.null))) else 0
        if sumE ≤ 61400 then pos (x - pos (1800 - used0)) else x
      else
        let sumE := aEink a + (if ads.length ≤ 1 then TaxKernel.K.«rentalIncome».int h else TaxKernel.K.«rentalIncome».int h / 2)
        if sumE ≤ 30700 then pos (x - 900) else x,
    acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«investmentLoanInterest», who := .household, name := "Schuldzinsen bei Einkünften aus Kapitalvermögen",
    statute := "EStG § 20 (9) S. 1 (Abzug der tatsächlichen Werbungskosten ausgeschlossen; nur der Sparer-Pauschbetrag)",
    taxable := fun h _ => TaxKernel.K.«investmentLoanInterest».int h, acts := [] },
  { key := TaxKernel.K.«tuitionPaid», who := .household, name := "Schulgeld als Sonderausgabe",
    statute := "EStG § 10 (1) Nr. 9 (30 % des Schulgelds für ein Kind mit Kindergeld, höchstens 5.000 EUR je Kind); vom Gesamtbetrag der Einkünfte abgezogen (§ 2 (4); Kapitalerträge nach § 32d ausgenommen, § 2 (5b)); anstelle des Sonderausgaben-Pauschbetrags (§ 10c: 36 EUR, bei Zusammenveranlagung 72 EUR), soweit ihn Zuwendungen (§ 10b) nicht schon übersteigen",
    taxable := fun h _ => let n := (((TaxKernel.K.«children».arr h).toList).filter (fun c => TaxKernel.K.«age».int c < 25)).length; min (bp (TaxKernel.K.«tuitionPaid».int h) 3000) (5000 * n),
    acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent"],
    std := some (fun h _ => pos (36 * (if TaxKernel.K.«married».bool h then 2 else 1) - TaxKernel.K.«charitable».int h)) },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Kapitalertragsteuer des Kindes (eigene Veranlagung)",
    statute := "EStG §§ 1, 20, 32d (das Kind ist selbst steuerpflichtig; Sparer-Pauschbetrag 1.000 EUR, § 20 (9))",
    taxable := fun c _ => TaxKernel.K.«childInvestmentIncome».int c, acts := [.own TaxKernel.K.«interest»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Lohnsteuer und Beiträge des Kindes",
    statute := "EStG §§ 1, 19 (das Kind ist selbst steuerpflichtig); SGB IV § 14",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Arbeitslohn an das Kind als Betriebsausgabe des Elternteils",
    statute := "EStG § 4 (4) (Arbeitsverhältnis mit Angehörigen, fremdüblich vereinbart und durchgeführt)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c then TaxKernel.K.«childEarnings».int c else 0, acts := [.sub TaxKernel.K.«selfEmployment» .pit] } ]

def rules25 : List Rule := deRules 96600 DeGlobal.Social.minijobAnnual
def rules26 : List Rule := deRules 101400 DeGlobal.Y2026.Social.minijobAnnual

/-- EStG § 10b (3) S. 3-4: the gift is valued at its gemeiner Wert only if its sale would not be taxable; otherwise at most
at its cost (shares and bonds, § 20 (2); land held less than ten years, § 23 (1) Nr. 1). -/
def deCharity (d : Json) : Option Json × Int :=
  let k := TaxKernel.K.«kind».str d
  let taxable := k == "listedShares" || k == "unlistedShares" || k == "bonds" ||
    ((k == "realEstate" || k == "land") && TaxKernel.K.«heldMonths».has d && TaxKernel.K.«heldMonths».int d < 120)
  charityRw2 true (if taxable then 1 else 2) d

def disp25 : List DispRule := [
  { key := TaxKernel.K.«acquiredBy», name := "Anschaffungskosten bei unentgeltlichem Erwerb",
    statute := "EStG § 20 (4) S. 6, § 23 (1) S. 3, § 17 (2) S. 5 (bei unentgeltlichem Erwerb: Anschaffung und Anschaffungskosten des Rechtsvorgängers)",
    rw := basisRw false false false },
  { key := TaxKernel.K.«donatedToCharity», name := "Sachspende an eine gemeinnützige Körperschaft",
    statute := "EStG § 10b (1) (Zuwendungen bis 20 % des Gesamtbetrags der Einkünfte), (3) S. 1-4 (Sachspende aus dem Privatvermögen: keine Veräußerung; gemeiner Wert, höchstens die Anschaffungskosten, wenn die Veräußerung steuerbar wäre)",
    rw := deCharity } ]

def disp26 : List DispRule := disp25

/-! Value of an inherited family home satisfying the donor-occupancy, acquirer-use and area conditions. -/
def transfer25 : List TransferRule := [
  { key := TaxKernel.K.«qualifyingHomeValue», name := "Qualifying family home value",
    statute := "ErbStG § 13 Abs. 1 Nr. 4b-4c, https://www.gesetze-im-internet.de/erbstg_1974/__13.html (inherited family home occupied by the deceased and promptly used by the heir; children and qualifying grandchildren limited to 200 square metres, continued use for ten years)",
    rw := fun _ xs => xs.map (fun j =>
      let eligible := TaxKernel.K.«kind».str j == "inheritance" &&
        (TaxKernel.K.«relation».str j == "spouse" || TaxKernel.K.«relation».str j == "child" || TaxKernel.K.«relation».str j == "grandchild")
      let cut := if eligible then min (pos (TaxKernel.K.«qualifyingHomeValue».int j)) (pos (TaxKernel.K.«value».int j)) else 0
      let j' := if cut == 0 then j else TaxKernel.K.«value».setInt j (TaxKernel.K.«value».int j - cut)
      if cut > 0 && TaxKernel.K.«assessed».has j then TaxKernel.K.«assessed».setInt j' (pos (TaxKernel.K.«assessed».int j - cut)) else j') } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)

end DeGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : DeGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : DeGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : DeGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : DeGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : DeGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : DeGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard DeGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard DeGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (DeGlobal.HouseholdConcepts.arr (DeGlobal.HouseholdConcepts.hhJ (DeGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (DeGlobal.HouseholdConcepts.num a "selfEmployment", DeGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (DeGlobal.HouseholdConcepts.arr (DeGlobal.HouseholdConcepts.hhJ (DeGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (DeGlobal.HouseholdConcepts.num a "selfEmployment", DeGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (DeGlobal.HouseholdConcepts.arr (DeGlobal.HouseholdConcepts.hhJ (DeGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (DeGlobal.HouseholdConcepts.num a "selfEmployment", DeGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: statute (EStG § 3 Nr. 21, § 40 (3) S. 3): wages left after a deduction do not become a Minijob
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":68,\"wages\":31236}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (DeGlobal.HouseholdConcepts.arr (DeGlobal.HouseholdConcepts.hhJ (DeGlobal.HouseholdConcepts.keepJobStatus g (DeGlobal.HouseholdConcepts.deductOn g 0 ["wages"] 24000) 0)) "adults").map (fun a => TaxKernel.K.«minijobIndividuallyTaxed».bool a) == [true]
    | .error _ => false)
  | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":68,\"wages\":31237}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (DeGlobal.HouseholdConcepts.arr (DeGlobal.HouseholdConcepts.hhJ (DeGlobal.HouseholdConcepts.keepJobStatus g (DeGlobal.HouseholdConcepts.deductOn g 0 ["wages"] 24000) 0)) "adults").map (fun a => TaxKernel.K.«minijobIndividuallyTaxed».bool a) == [false]
    | .error _ => false)
  | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":68,\"wages\":7236}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (DeGlobal.HouseholdConcepts.arr (DeGlobal.HouseholdConcepts.hhJ (DeGlobal.HouseholdConcepts.keepJobStatus g (DeGlobal.HouseholdConcepts.deductOn g 0 ["wages"] 1000) 0)) "adults").map (fun a => TaxKernel.K.«minijobIndividuallyTaxed».bool a) == [false]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end

-- B9 statute tests: begin (household rules 2026, wrong-number detection)
/- B9: the 2026 household rules (rules26) had no test; each guard calls the rule's `taxable` on the person and household
objects (euros). Hand arithmetic from the saved in-force texts:
* EStG § 3 Nr. 21 (law/estg___3.txt, from 1.1.2026: "bis zu einer Höhe von insgesamt 24 000 Euro im Jahr"): aged 67 in 2026
  (born 1959, Regelaltersgrenze 66 years 2 months reached in 2025), wages 30 000 -> 24 000; wages at the 2026 Minijob limit
  12 x 603 = 7 236 (SGB IV § 8 (1a): 13,90 x 130 / 3 = 602,33 -> 603; a Minijob pays § 172 (3) SGB VI, not § 172 (1)) -> 0;
  7 237 -> 7 237.
* EStG § 3 Nr. 39 (law/estg___3.txt: "soweit der Vorteil insgesamt 2 000 Euro im Kalenderjahr nicht übersteigt"): benefit 3 500
  under a scheme offered to all employees -> 1 500 taxable; outside a scheme -> 3 500.
* EStG § 13 (3) (law/estg___13_gl_20261212.md: 900 Euro; Summe der Einkünfte not above 30 700 Euro; doubled when spouses are
  assessed jointly) with § 9a S. 1 Nr. 1 a 1 230 and Nr. 3 102 Euro (law/estg___9a_20261211.txt): farm 5 000 + wages 26 930
  (26 930 - 1 230 + 5 000 = 30 700) -> 4 100; wages 26 931 (30 701) -> 5 000; pension 25 802 (25 802 - 102 + 5 000 = 30 700) ->
  4 100; 25 803 -> 5 000; married: farm 3 000 + wages 30 000 and spouse wages 30 860 (31 770 + 29 630 = 61 400) -> 1 200,
  spouse 30 861 -> 3 000; each spouse farm 1 000 (second spouse, the first used 1 000 of the joint 1 800) -> 200.
* EStG § 10 (1) Nr. 9 (law/estg___10_20261211.txt: 30 Prozent des Entgelts, "höchstens 5 000 Euro" a child with Kindergeld,
  here under 25) and § 10c (36 / 72 Euro): 12 345 for one child -> 3 703 (3 703,50 down); 40 000 for children 10, 24, 25 ->
  2 x 5 000 = 10 000; the Pauschbetrag it replaces: married with 30 of gifts -> 72 - 30 = 42, single -> 36. -/
section B9Hh
open Lean
private def b9j (s : String) : Json := match Json.parse s with | .ok j => j | .error _ => Json.null
-- provenance: statute (EStG § 3 Nr. 21, SGB IV § 8 (1a), law/estg___3.txt)
#guard [("{\"age\":67,\"wages\":30000}", 24000), ("{\"age\":70,\"wages\":7236}", 0), ("{\"age\":70,\"wages\":7237}", 7237)].all fun (a, x) =>
  (DeGlobal.HouseholdConcepts.rules26.find? (·.name == "Aktivrente: steuerfreier Arbeitslohn nach Erreichen der Regelaltersgrenze")).map (fun r => r.taxable (b9j a) (b9j "{}")) == some x
-- provenance: statute (EStG § 3 Nr. 39, law/estg___3.txt)
#guard [("{\"employeeShareBenefit\":3500,\"employeeShareScheme\":true}", 1500), ("{\"employeeShareBenefit\":3500,\"employeeShareScheme\":false}", 3500)].all fun (a, x) =>
  (DeGlobal.HouseholdConcepts.rules26.find? (·.name == "Lohnsteuer und Beiträge auf Vermögensbeteiligungen")).map (fun r => r.taxable (b9j a) (b9j "{}")) == some x
-- provenance: statute (EStG § 13 (3), § 9a S. 1 Nr. 1 a, Nr. 3, law/estg___13_gl_20261212.md, law/estg___9a_20261211.txt)
#guard [("{\"farmIncome\":5000,\"wages\":26930}", "{\"adults\":[{\"farmIncome\":5000,\"wages\":26930}]}", 4100),
    ("{\"farmIncome\":5000,\"wages\":26931}", "{\"adults\":[{\"farmIncome\":5000,\"wages\":26931}]}", 5000),
    ("{\"farmIncome\":5000,\"pension\":25802}", "{\"adults\":[{\"farmIncome\":5000,\"pension\":25802}]}", 4100),
    ("{\"farmIncome\":5000,\"pension\":25803}", "{\"adults\":[{\"farmIncome\":5000,\"pension\":25803}]}", 5000),
    ("{\"farmIncome\":3000,\"wages\":30000}", "{\"married\":true,\"adults\":[{\"farmIncome\":3000,\"wages\":30000},{\"wages\":30860}]}", 1200),
    ("{\"farmIncome\":3000,\"wages\":30000}", "{\"married\":true,\"adults\":[{\"farmIncome\":3000,\"wages\":30000},{\"wages\":30861}]}", 3000),
    ("{\"farmIncome\":1000,\"wages\":20000}", "{\"married\":true,\"adults\":[{\"farmIncome\":1000},{\"farmIncome\":1000,\"wages\":20000}]}", 200)].all fun (a, h, x) =>
  (DeGlobal.HouseholdConcepts.rules26.find? (·.name == "Einkommensteuer auf Einkünfte aus Land- und Forstwirtschaft")).map (fun r => r.taxable (b9j a) (b9j h)) == some x
-- provenance: statute (EStG § 10 (1) Nr. 9, § 10c, law/estg___10_20261211.txt)
#guard [("{\"tuitionPaid\":12345,\"children\":[{\"age\":10}]}", 3703), ("{\"tuitionPaid\":40000,\"children\":[{\"age\":10},{\"age\":24},{\"age\":25}]}", 10000)].all fun (h, x) =>
  (DeGlobal.HouseholdConcepts.rules26.find? (·.name == "Schulgeld als Sonderausgabe")).map (fun r => r.taxable (b9j h) (b9j "{}")) == some x
#guard [("{\"married\":true,\"charitable\":30}", 42), ("{\"charitable\":0}", 36)].all fun (h, x) =>
  (DeGlobal.HouseholdConcepts.rules26.find? (·.name == "Schulgeld als Sonderausgabe")).map (fun r => r.std.map (fun f => f (b9j h) (b9j "{}"))) == some (some x)
end B9Hh
-- B9 statute tests: end
