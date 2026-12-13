import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import AuGlobal.Stack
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

namespace AuGlobal.HouseholdConcepts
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
  /-- AU s.82-10(3) maximum rate, ordinary assessment for supported within-cap payments. -/
  | auEtp (name : String) (incomeRateBp : Int)
  /-- ITRA1986Sch7PartIcl1(aa), MLA1986s.8B: above-cap annual component. -/
  | auEtpExcess (name : String) (incomeRateBp : Int)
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
  /-- FBTAA 1986 s.5B(1C): retain the exact statutory fraction through final tax rounding. -/
  | levyFraction (o : Oecd) (bearer : Bearer) (level : Level) (name : String) (numerator denominator : Int)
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
  /-- Full taxable component before a statutory cap; used to restrict annual assessment to wholly within-cap cases. -/
  fullTaxable : Option (Json → Json → Int) := none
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

/-- Qualified whole AUD amount; fractional or negative declarations are not collapsed. -/
def auWholeAmount (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    if n.mantissa < 0 || n.mantissa % d != 0 then none else some (n.mantissa / d)
  | _ => none

/-- ITAA1997ss82-10/82-130,83-170(2)-(3),83-175: one complete income-year
statement of qualified instalments of the same termination and payment category.
The qualification flag supplies s82-130 timing/receipt/exclusions and the amount's
correct component valuation: ordinary amounts are wholly taxable, with no invalidity
or pre-July1983 segment; genuine redundancy is one qualified s83-175 entitlement.
The category flag supplies one uniform wholly taxable ETP category (non-excluded,
or age-condition-only redundancy under82-10(6)(a)), or that one genuine redundancy
entitlement; completeness includes every life-benefit ETP in the year.
Earlier-year all-payment concession bases reduce the cap under82-10(8)(b).
Do not collapse separate terminations, mixed years/categories or incomplete statements.
Official vol3 2025-01-01 SHAce2a50385c1b984d4fa4a6142615aab6201f052ccec1a3f1e3ec0c4603cfbc4d;
2026-07-01 SHAac968423f77aa83101f390cbcc5d8303911787a2dad561429a21b56160f4ff8f.
https://www.legislation.gov.au/C2004A05138/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_3/document_3.html
https://www.legislation.gov.au/C2004A05138/2026-07-01/2026-07-01/text/original/epub/OEBPS/document_3/document_3.html -/
def auAnnualTerminationTotal (year : Int) (p : Json) : Option Int :=
  let ys := (TaxKernel.K.«terminationPayments».arr p).toList
  let tid := TaxKernel.K.«terminationId».str (ys.headD Json.null)
  if (year != 2025 && year != 2026) || ys.isEmpty || tid == "" ||
      !TaxKernel.K.«terminationPaymentsComplete».bool p || !TaxKernel.K.«terminationPaymentsQualified».bool p ||
      !TaxKernel.K.«terminationPaymentsSameCategory».bool p then none else
  if !ys.all (fun j => TaxKernel.K.«terminationId».str j == tid && auWholeAmount j "year" == some year) then none else
  if TaxKernel.K.«genuineRedundancyTaxFreeUsed».has p && auWholeAmount p "genuineRedundancyTaxFreeUsed" != some 0 then none else
  -- s83-170(3): "number of whole years"; validate the serviceYears field read by auEtp.
  if TaxKernel.K.«genuineRedundancy».bool p && (auWholeAmount p "serviceYears").isNone then none else
  -- s82-10(4)(b): prior-year same-termination amounts also reduce the cap.
  -- s82-10(8)(b) imposes the all-payment history limit even on excluded components.
  if TaxKernel.K.«etpEarlierYearsSameTermination».has p &&
      (auWholeAmount p "etpEarlierYearsSameTermination").isNone then none else
  match ys.mapM (fun j => auWholeAmount j "amount") with
  | none => none
  | some amounts =>
    let total := isum amounts
    if TaxKernel.K.«terminationPayment».has p && auWholeAmount p "terminationPayment" != some total then none else some total

def auAnnualTerminationInput (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let yr : Int := (m.year)
  let h := hhJ g
  if TaxKernel.K.«year».has h && TaxKernel.K.«year».int h != yr then g else
  let ads := ((TaxKernel.K.«adults».arr h).toList).map fun p =>
    match auAnnualTerminationTotal yr p with
    | some total => TaxKernel.K.«terminationPayment».setInt p total
    | none => p
  withHh g (h.setObjVal! TaxKernel.K.«adults».name (Json.arr ads.toArray))

def auAnnualTerminationUnknown (m : GlobalModel) (rs : List Rule) (g : CanonGlobal) : List String :=
  if g.entity == .company || !(rs.any (fun r => r.key.name == TaxKernel.K.«terminationPayment».name)) then [] else
  let yr : Int := (m.year)
  (((TaxKernel.K.«adults».arr (hhJ g)).toList).zipIdx).filterMap fun (p, i) =>
    if !TaxKernel.K.«terminationPayments».has p then none else
    if (TaxKernel.K.«year».has (hhJ g) && TaxKernel.K.«year».int (hhJ g) != yr) || (auAnnualTerminationTotal yr p).isNone then
      some s!"1100 annual termination payments adult {i+1}: require a complete qualified same-category statement, one terminationId and income year2025/2026, nonnegative whole amounts, consistent scalar total, service years for genuine redundancy, no separately counted same-year tax-free instalments, and qualified prior-year all-payment concession history; declared scalar tax remains computed"
    else none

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

/-- ITAA1997s.82-10 and MLA1986ss.6-8B: ordinary annual cash assessment used for ETP rate ceilings and levy differences. -/
def auEtpAssessment (m : GlobalModel) (args : List String) (g : CanonGlobal) : AuTax.Result :=
  let c := AuGlobal.Stack.freezeSbitoCanon (m.route g)
  let c := AuGlobal.Stack.cgt.into.addAll c (AuGlobal.Stack.cgt.amounts c.adults.length g)
  AuTax.compute (_root_.parseHousehold c.raw
    (args.contains "--es" || args.contains "--oecd")
    (args.contains "--income-support" || args.contains "--oecd"))

/-- Annual one-adult resident scope; partial-year cover and other repayment treatments require separate inputs. -/
def auEtpSimple (g : CanonGlobal) (person : Json) : Bool :=
  let h := hhJ g
  (g.household.year == 2025 || g.household.year == 2026) &&
    ((TaxKernel.K.«adults».arr h).toList).length == 1 && ((TaxKernel.K.«children».arr h).toList).isEmpty &&
    !TaxKernel.K.«married».bool h && TaxKernel.K.«age».int person ≥ 18 && !TaxKernel.K.«helpDebt».bool person

/-- Qualified ordinary non-resident Australian taxable life-benefit ETP, full income-year:
nonResidentEtpOrdinary supplies normal PartII status (no working holiday/special averaging
or treaty-exempt payment) and prescribed Medicare status for the whole year/dependants.
Scope: one adult, no family/HELP, assessable receipts only ordinary wages plus this ETP,
no other offsets/deductions. ITAA1997s82-10; ITRA1986Sch7PtIIcl1; ITAA1936ss251T/251U.
Both2025/2026. A bare taxResident=false does not establish every extra condition. -/
def auEtpForeignSimple (g : CanonGlobal) (person : Json) : Bool :=
  let h := hhJ g
  let zeroFields := ["selfEmployment", "pension", "interest", "dividends", "capitalGains",
    "rentalIncome", "charitable", "superContrib", "pensionContributions", "frankingCredit", "investmentLoanInterest", "financialInvestmentLoss",
    "wagesForWorkAbroad"]
  let zero (p : Json) := zeroFields.all (fun k => !has p k || auWholeAmount p k == some 0)
  auEtpSimple g person && TaxKernel.K.«nonResidentEtpOrdinary».bool person &&
    person.getObjValD TaxKernel.K.«taxResident».name == Json.bool false && zero h && zero person &&
    !TaxKernel.K.«netSmallBusinessIncome».has person && !TaxKernel.K.«seniorRebateEntitled».bool person &&
    (if TaxKernel.K.«wages».has person then (auWholeAmount person "wages").isSome else true) &&
    g.incomes.isEmpty && g.disposals.isEmpty

def auEtpForeignStatute : String :=
  "; ITRA1986Sch7PtIIcl1: ordinary nonresident30/37/45%, ETP remainder45%; ITAA1997s82-10 maximum15/30%; ITAA1936ss251T(a),251U(1)(d)/(2),MLA1986s8B(1): qualified full-year prescribed status, no Medicare/MLS"

def auEtpForeignUnknown (rs : List Rule) (g : CanonGlobal) : List String :=
  if g.entity == .company || !(rs.any (fun r => r.key.name == TaxKernel.K.«terminationPayment».name)) then [] else
  (((TaxKernel.K.«adults».arr (hhJ g)).toList).zipIdx).filterMap fun (p, i) =>
    if p.getObjValD TaxKernel.K.«taxResident».name != Json.bool false ||
        (!TaxKernel.K.«terminationPayment».has p && !TaxKernel.K.«terminationPayments».has p) || auEtpForeignSimple g p then none else
      some s!"1100 foreign-resident termination payment adult {i+1}: qualified ordinary Australian tax and full-year prescribed Medicare status required; other receipts, offsets, family or repayment treatments need separate assessment"

/-- ITRA1986s.3 separates the remainder from ordinary income. Restrict split-rate assessment
    to full annual income with no remaining LITO/SAPTO phase and no declared small-business offset. -/
def auEtpPartialReady (m : GlobalModel) (args : List String) (g : CanonGlobal) (person : Json) : Bool :=
  -- ITAA1997s.61-110(1)(b): entitlement uses taxable income "for the year".
  -- Include the full taxable ETP to determine whether annual offset phases are exhausted.
  let full := pos (TaxKernel.K.«_auEtpFullTaxableComponent».int person)
  let finalG := withHh g (addTo (hhJ g) 0 "wages" full)
  let final := auEtpAssessment m args finalG
  !TaxKernel.K.«netSmallBusinessIncome».has person && final.persons.all (fun x =>
    x.basicTax > 0 && x.lito == 0 && x.seniorOffset == 0 && x.smallBusinessOffset == 0)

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
  | .auEtp name rate =>
    -- ITAA1997s.82-10(3): income tax on within-cap component does not exceed15%/30%.
    -- ITRA1986s.3 excludes any above-cap remainder from ordinary taxable income.
    let full := pos (if TaxKernel.K.«_auEtpFullTaxableComponent».has person then
      TaxKernel.K.«_auEtpFullTaxableComponent».int person else TaxKernel.K.«terminationPayment».int person)
    let simple := auEtpSimple g person && (x == full || auEtpPartialReady m args g person)
    let foreign := auEtpForeignSimple g person
    -- PartII ordinary marginal rates are at least30%, so the15/30% ETP ceiling binds.
    let (t, adjustment) := if foreign then (bp x rate, 0) else if !simple then (bp x (rate + 200), 0) else
      let g' := withHh g (addTo h ai "wages" x)
      let before := auEtpAssessment m args g
      let after := auEtpAssessment m args g'
      let rateCap := x * rate / 100
      let gross := min (pos (isum (after.persons.map (·.basicTax)) -
        isum (before.persons.map (·.basicTax)))) rateCap
      let annualOffsets := x == full && !TaxKernel.K.«netSmallBusinessIncome».has person
      let annualDelta := if !annualOffsets then 0 else
        -- ITAA1997s.4-10(3),63-10: adjust basic liability for the maximum-rate
        -- offset BEFORE annual nonrefundable LITO/SAPTO and refundable franking.
        -- Their clipped full-assessment sum can be used because this adjusted
        -- basic liability does not exceed the ordinary full-assessment liability.
        let basic := isum (before.persons.map (·.basicTax)) + gross
        let offsets := isum (after.persons.map (fun x => x.lito + x.seniorOffset))
        let franking := isum (after.persons.map (·.frankingCredit))
        pos (pos (basic - offsets) - franking - before.incomeTax)
      let income := if annualOffsets then min annualDelta rateCap
        else if x == full then min (pos (after.incomeTax - before.incomeTax)) rateCap
        else gross
      let levy := after.medicareLevy - before.medicareLevy
      let surcharge := after.mls - before.mls
      ((income + levy + surcharge) / 100,
        if annualOffsets then pos (annualDelta - rateCap) / 100 else 0)
    let cs := (if t == 0 then [] else
      [flatCharge .pit name t (statute := r.statute ++ (if foreign then auEtpForeignStatute else "")) (base := x)]) ++
      (if adjustment == 0 then [] else
      [flatCharge .pit "Annual income tax offset adjustment for termination income" adjustment
        (statute := "ITAA 1997 ss.4-10(3),61-115,63-10; ITAA1936s.160AAAA: annual offset reduction on ordinary income separately from the ETP maximum rate")
        (base := adjustment)])
    if cs.isEmpty then st else { st with out := st.out ++ cs }
  | .auEtpExcess name rate =>
    -- ITRA1986Sch7PartIcl1(aa):45% for the employment termination remainder.
    -- MLA1986ss.6,8B: annual taxable income includes that remainder for levies.
    let full := pos (TaxKernel.K.«_auEtpFullTaxableComponent».int person)
    let simple := auEtpSimple g person && TaxKernel.K.«_auEtpFullTaxableComponent».has person &&
      x ≤ full && auEtpPartialReady m args g person
    let foreign := auEtpForeignSimple g person
    -- PartIIcl1(aa):45% on the remainder; prescribed status excludes levy/MLS.
    let t := if foreign then bp x rate else if !simple then bp x (rate + 200) else
      let gWithin := withHh g (addTo h ai "wages" (full - x))
      let gFull := withHh g (addTo h ai "wages" full)
      let before := auEtpAssessment m args gWithin
      let after := auEtpAssessment m args gFull
      let levy := after.medicareLevy - before.medicareLevy
      let surcharge := after.mls - before.mls
      (x * rate / 100 + levy + surcharge) / 100
    let adjustment := if foreign || !simple then 0 else
      -- ITAA1997s.61-110,63-10; ITAA1936s.160AAAA: ordinary income was initially
      -- assessed alone. Restore only offsets actually used there, now unavailable
      -- on full-year taxable/rebate income. No small-business offset in this scope.
      let base := auEtpAssessment m args g
      isum (base.persons.map (fun x => x.lito + x.seniorOffset)) / 100
    let cs := (if t == 0 then [] else
      [flatCharge .pit name t (statute := r.statute ++ (if foreign then auEtpForeignStatute else "")) (base := x)]) ++
      (if adjustment == 0 then [] else
      [flatCharge .pit "Annual income tax offset adjustment for termination income" adjustment
        (statute := "ITAA 1997 ss.61-110(1)(b),63-10; ITAA1936s.160AAAA: full annual taxable/rebate income removes offsets initially used against ordinary income")
        (base := adjustment)])
    if cs.isEmpty then st else { st with out := st.out ++ cs }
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
  | .levyFraction o br lv name numerator denominator =>
    let t := x * numerator / denominator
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
    -- AU ITAA1997 s.82-10(4)(c),(5): cap uses this taxpayer's other taxable income,
    -- after deductions and non-assessable receipts; preserve per-adult allocation.
    let pForTax :=
      if r.key.name == TaxKernel.K.«terminationPayment».name && r.who == .adult &&
          (st.g.household.year == 2025 || st.g.household.year == 2026) then
        let c := AuGlobal.Stack.freezeSbitoCanon (m.route st.g)
        let c := AuGlobal.Stack.cgt.into.addAll c (AuGlobal.Stack.cgt.amounts c.adults.length st.g)
        let line := m.pit args c
        let person := ((TaxKernel.K.«persons».arr (line.getObjValD TaxKernel.K.«detail».name)).toList).getD i Json.null
        if TaxKernel.K.«taxableIncome».has person then setI (TaxKernel.K.«_auEtpRuleYear».setInt p (Int.ofNat st.g.household.year)) "_auEtpOtherTaxableIncome" (TaxKernel.K.«taxableIncome».int person) else p
      else p
    let x := r.taxable pForTax h0
    let pForActs := match r.fullTaxable with
      | some full => TaxKernel.K.«_auEtpFullTaxableComponent».setInt p (full pForTax h0)
      | none => p
    if x == 0 then st else r.acts.foldl (runAct m args r i pForActs x) st) st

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
  rs.any (fun r => (people r h).any (fun (_, p) => has p r.key || (r.key.name == TaxKernel.K.«terminationPayment».name && TaxKernel.K.«terminationPayments».has p))) || ds.any (fun r => (dispOf g).any (fun d => has d r.key))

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
  -- Ordinary income adjustments and pooled deductions precede ETP cap valuation.
  let st := (rs.filter (fun r => r.key.name != TaxKernel.K.«terminationPayment».name)).foldl (runRule m args (hhJ g)) st
  let st := if st.pool.isEmpty then st else runPool m args (hhJ g) st
  ((rs.filter (fun r => r.key.name == TaxKernel.K.«terminationPayment».name)).foldl (runRule m args (hhJ g)) st).out

def familyName : String := "household concepts (optional inputs)"

def family (m : GlobalModel) (rs : List Rule) (ds : List DispRule) : Family :=
  { name := familyName, covers := [],
    run := fun args g _ => if g.entity == .company || !present rs ds g then [] else
      runAll m rs ds args (auAnnualTerminationInput m g) }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A line without the concept keys: the family books nothing. -/
theorem family_none (m : GlobalModel) (rs : List Rule) (ds : List DispRule) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : present rs ds g = false) : (family m rs ds).run args g prev = [] := by
  simp [family, h]

def wrap (rs : List Rule) (ds : List DispRule) (m : GlobalModel) : GlobalModel :=
  if rs.isEmpty && ds.isEmpty then m else
    { m with
      families := m.families ++ [family m rs ds]
      unsupported := fun args g => m.unsupported args g ++ auAnnualTerminationUnknown m rs g ++ auEtpForeignUnknown rs g }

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

end AuGlobal.HouseholdConcepts

namespace AuGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Australia (ITAA 1997, ITAA 1936, FBTAA 1986; legislation.gov.au) -/

/-- ITAA 1997 s. 83-170: tax-free part of a genuine redundancy (or early retirement scheme) payment: base amount plus
service amount for each completed year of service (indexed); the rest of the payment is an employment termination
payment (ETP) -/
def auEtp (a : Json) (grBase grPer : Int) : Int :=
  let t := pos (TaxKernel.K.«terminationPayment».int a)
  if TaxKernel.K.«genuineRedundancy».bool a then
    -- ITAA1997s.83-170(2): "So much of the relevant payment as does not exceed"
    -- the(3) amount; s.83-175(1) one redundancy entitlement. For instalments
    -- of that same qualified entitlement in the same income year, declare
    -- genuineRedundancyTaxFreeUsed: the earlier wholly tax-free part already
    -- allocated under(2). No earlier taxable ETPs, other redundancies or years.
    -- Qualification under83-175 remains supplied by genuineRedundancy.
    let used := pos (TaxKernel.K.«genuineRedundancyTaxFreeUsed».int a)
    let available := pos (grBase + grPer * pos (TaxKernel.K.«serviceYears».int a) - used)
    pos (t - available)
  else t
/-- the cap that limits the concessional rate: the ETP cap for an excluded ETP (a genuine redundancy payment above
its tax-free part, s. 82-10 (4)), else the smaller of the ETP cap and the whole-of-income cap of 180,000 AUD less
the other taxable income of the year -/
def auEtpCap (a : Json) (etpCap : Int) : Int :=
  -- ITAA1997s.82-10(8)(b): cap "reduced (but not below zero)" by amounts
  -- worked out under(4) for earlier life-benefit payments from the same
  -- employment termination, "whether in the income year or an earlier income year".
  -- etpEarlierYearsSameTermination declares that qualified(4) total from years
  -- before this one, not gross payments. Under(8)(b) the same all-payment limit
  -- applies to ordinary and excluded taxable components. One current-year scalar
  -- or complete uniform annual statement; mixed/incomplete current-year histories separate.
  -- Earlier-year amounts do not enter this year's whole-income-cap taxable income.
  -- Current-year aggregation, prior redundancy tax-free parts and mixed/excluded
  -- histories require separate rules. Both official2025-01-01/2026-07-01versions.
  let yr := TaxKernel.K.«_auEtpRuleYear».int a
  -- s82-10(8)(b) applies to ALL life-benefit termination payments, including excluded payments.
  let history := if yr == 2025 || yr == 2026 then
    pos (TaxKernel.K.«etpEarlierYearsSameTermination».int a) else 0
  let available := pos (etpCap - history)
  -- s82-10(6)(a): "would be genuine redundancy payments but for paragraph83-175(2)(a)".
  -- Qualified redundancyAgeConditionOnly: satisfies every other s83-175 condition,
  -- amount is the wholly taxable life-benefit ETP component (s82-130), not a genuine
  -- tax-free redundancy payment under83-170. Ordinary taxable-income cap is absent;
  -- the ETP cap and all earlier(4) concession bases still apply under(8).
  let ageOnly := (yr == 2025 || yr == 2026) && TaxKernel.K.«redundancyAgeConditionOnly».bool a
  if TaxKernel.K.«genuineRedundancy».bool a || ageOnly then available
  else
    -- s.82-10(4)(c): "$180,000, reduced ... by your taxable income"; s.82-10(5) excludes
    -- the current/later ETP components. The core ordinary-income return supplies the base.
    let other := if TaxKernel.K.«_auEtpOtherTaxableIncome».has a then TaxKernel.K.«_auEtpOtherTaxableIncome».int a
      else TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a + TaxKernel.K.«pension».int a
    min available (pos (180000 - other))

def auRules (lct grBase grPer etpCap : Int) : List Rule := [
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "ETP taxable component within the cap (preservation age or over)",
    statute := "ITAA 1997 s. 82-130 (life benefit ETP), s. 82-10 (2) and (4) (taxable component taxed at no more than 15 % within the ETP cap at or above preservation age; 30 % below it), s. 83-170 (tax-free part of a genuine redundancy payment); Medicare levy 2 %",
    taxable := fun a _ => if TaxKernel.K.«age».int a ≥ 60 then min (auEtp a grBase grPer) (auEtpCap a etpCap) else 0,
    fullTaxable := some (fun a _ => auEtp a grBase grPer),
    acts := [.auEtp "Tax on employment termination payment (within cap)" 1500] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "ETP taxable component within the cap (below preservation age)",
    statute := "ITAA 1997 s. 82-10 (3) (taxable component taxed at no more than 30 % within the ETP cap below preservation age); Medicare levy 2 %",
    taxable := fun a _ => if TaxKernel.K.«age».int a < 60 then min (auEtp a grBase grPer) (auEtpCap a etpCap) else 0,
    fullTaxable := some (fun a _ => auEtp a grBase grPer),
    acts := [.auEtp "Tax on employment termination payment (within cap)" 3000] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "ETP taxable component above the cap",
    statute := "ITRA 1986 s. 3 and Schedule 7 Part I clause 1(aa), ITAA 1997 s. 82-10 (top marginal rate 45 % on the taxable component above the applicable cap: ETP cap 245,000 AUD in 2024-25 and 260,000 AUD in 2025-26, whole-of-income cap 180,000 AUD for non-excluded ETPs); Medicare levy 2 %",
    taxable := fun a _ => pos (auEtp a grBase grPer - auEtpCap a etpCap),
    fullTaxable := some (fun a _ => auEtp a grBase grPer),
    acts := [.auEtpExcess "Tax on employment termination payment (above cap)" 4500] },
  { key := TaxKernel.K.«businessRevenue», who := .adult, name := "Business income",
    statute := "ITAA 1997 s. 6-5 (ordinary income), s. 8-1 (general deductions)",
    taxable := fun a _ => let r := TaxKernel.K.«businessRevenue».int a; pos (r - TaxKernel.K.«businessCosts».int a), acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«retirementLumpSum», who := .adult, name := "Superannuation lump sum before age 60",
    statute := "ITAA 1997 s. 301-10 (60 or over: not assessable), s. 301-35 (below preservation age, 60 from 1 July 2024: taxable component taxed at no more than 20 % plus Medicare levy 2 %)",
    taxable := fun a _ => if TaxKernel.K.«age».int a < 60 then TaxKernel.K.«retirementLumpSum».int a else 0,
    acts := [.flat "Tax on superannuation lump sum" 2200] },
  -- ITAA 1997 s. 295-160, item 1: "Contribution to provide superannuation benefits for someone else";
  -- ITRA 1986 s. 26(1)(a): "in respect of the low tax component—15%".
  -- No member-cap limit on the receiving complying fund's contribution income.
  -- Official 2025-01-01 / 2026-07-01 copies, hashes and URLs:
  -- jobs/ownau/law_fetches.md (the same sources as AuTax.Person.contribTaxC).
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Contributions tax on employer contributions",
    statute := "ITAA 1997 s. 295-160, table item 1; ITRA 1986 s. 26(1)(a) (15 % in the complying fund)",
    taxable := fun a _ => pos (TaxKernel.K.«employerPensionContribution».int a), acts := [.flat "Contributions tax (15 %)" 1500] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Excess concessional contributions",
    statute := "ITAA 1997 s. 291-15 (excess included in assessable income with a 15 % offset)",
    taxable := fun a _ => pos (TaxKernel.K.«employerPensionContribution».int a - 30000),
    acts := [.add TaxKernel.K.«wages» .pit, .credit "Excess concessional contributions offset" 1500 (-1) false] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Division 293 tax",
    statute := "ITAA 1997 Div 293, s. 293-20 (15 % on concessional contributions above the 250,000 AUD threshold)",
    -- ITAA 1997 s.291-15(a): excess "is included in your assessable income";
    -- s.293-20(1): "income for surcharge purposes" + low tax contributions, "exceeds $250,000".
    -- s.293-25(b) subtracts excess only from low tax contributions, not assessable income.
    -- Same operative text in held 2025-01-01 and 2026-07-01 vol.6; evidence: ownaub/law-*.txt.
    taxable := fun a _ => let x := min (TaxKernel.K.«employerPensionContribution».int a) 30000;
      let excess := pos (TaxKernel.K.«employerPensionContribution».int a - x)
      -- ITAA1997s.995-1 income for surcharge purposes (b): "reportable fringe benefits total".
      -- s.293-20(1) disregards reportable super contributions, not reportable fringe benefits.
      -- FBTAA135P(1)-(2): individual benefit "more than $2,000", gross-up 1/(1-rate).
      -- Infer only the sole ordinary employer's non-remote annual housing benefit;
      -- its input is for the FBT year ending 31 March in this income year. Declared
      -- annual totals take precedence, including zero; mixed benefits require that total.
      -- 2025/2026 official s.995-1 and135P sources/hashes: ownaub/report.md X-ec30bda7.
      let declared := match a.getObjVal? TaxKernel.K.«reportableFringeBenefitsTotal».name with
        | .ok (.num _) => true
        | _ => false
      let housing := pos (TaxKernel.K.«employerHousingValue».int a)
      let ordinary := TaxKernel.K.«employerKind».str a == "" || TaxKernel.K.«employerKind».str a == "other"
      let mixed := ["packagedBenefits", "mealEntertainment", "companyCarListPrice", "carBaseValue", "lafhaAllowance"].any
        (fun k => num a k != 0)
      let reportable := if declared then pos (TaxKernel.K.«reportableFringeBenefitsTotal».int a)
        else if ordinary && !mixed && housing > 2000 then housing * 100 / 53 else 0
      min x (pos (TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a + excess + reportable + x - 250000)),
      acts := [.flat "Division 293 tax" 1500] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Fringe benefits tax: car (statutory formula)",
    statute := "FBTAA 1986 s. 9 (20 % of the base value), s. 5B (type 1 gross-up 2.0802), s. 5 (47 %); s. 8A (zero or low emission cars below the luxury car tax threshold exempt)",
    taxable := fun a _ => let p := TaxKernel.K.«companyCarListPrice».int a;
      if TaxKernel.K.«carFuelType».str a == "electric" && p ≤ lct then 0 else bp p 2000,
    acts := [.levy .pit .employer .central "Fringe benefits tax (car)" 9777] },
  { key := TaxKernel.K.«employeeShareBenefit», who := .adult, name := "Discount on ESS interests",
    statute := "ITAA 1997 s. 83A-25 (discount included in assessable income), s. 83A-35 (1)-(2) (1,000 AUD reduction for taxed-upfront schemes when adjusted taxable income does not exceed 180,000 AUD)",
    taxable := fun a _ =>
      let x := TaxKernel.K.«employeeShareBenefit».int a
      let ati := TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a + TaxKernel.K.«pension».int a + x
      if TaxKernel.K.«employeeShareScheme».bool a && ati ≤ 180000 then pos (x - 1000) else x,
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«farmIncome», who := .adult, name := "Primary production income",
    statute := "ITAA 1997 s. 6-5 (business income), Div 392 (averaging of primary producers' income, not applied)",
    taxable := fun a _ => TaxKernel.K.«farmIncome».int a, acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«homeLoanInterest», who := .household, name := "Interest on a home loan",
    statute := "ITAA 1997 s. 8-1 (2) (b) (losses or outgoings of a private or domestic nature not deductible)",
    taxable := fun h _ => TaxKernel.K.«homeLoanInterest».int h, acts := [] },
  { key := TaxKernel.K.«investmentLoanInterest», who := .household, name := "Interest on money borrowed to earn assessable income",
    statute := "ITAA 1997 s. 8-1 (1) (deductible, also against other income); deducted from assessable income of every kind (s. 4-15: taxable income is assessable income less deductions; a net capital gain enters after the 50 % discount, s. 102-5); franked dividends not used as a base here (gross-up and offset, Div 207)",
    -- ITAA1997s8-1(1)(a): the individual who incurred the qualified cost gets the deduction.
    -- 2025/2026 core assessment reads the equal-owner household shares and separate adult costs;
    -- do not deduct the same amount again from adult0. Earlier-key rewrite is retained.
    -- Official vol1 2025-01-01 PDF SHA77c9c65a8cc6afa543a6b7078ff71756b17b53b832358c4129ada504583c074e;
    -- 2026-06-27 PDF SHA5a84cfa8adfc1d9f077cba047e875bbdaefc8a0225002db5fd748bc6d65fe108.
    taxable := fun h _ => let y := if TaxKernel.K.«year».has h then TaxKernel.K.«year».int h else 2025
      if y == 2025 || y == 2026 then 0 else TaxKernel.K.«investmentLoanInterest».int h, acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent", "interest", "incomes:interest", "capitalGains*5000"] },
  { key := TaxKernel.K.«childInvestmentIncome», who := .child, name := "Unearned income of a minor",
    statute := "ITAA 1936 Div 6AA, s. 102AC (eligible income of a person under 18); Income Tax Rates Act 1986 Sch. 11",
    taxable := fun c _ => TaxKernel.K.«childInvestmentIncome».int c, acts := [.alias TaxKernel.K.«unearnedIncome»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "The child's own tax on employment income (excepted income)",
    statute := "ITAA 1936 s. 102AE (2) (a) (employment income of a minor taxed at ordinary rates)",
    -- model review, 2 Dec 2026 (key request AU childReasonableWage; X-7f4b15b0): ITAA 1997 s. 26-35 (4) (Compilation No. 265):
    -- "To the extent that subsection (1) stops you deducting an amount, the amount is neither assessable income, nor
    -- exempt income, of the related entity": the part of the wage above `childReasonableWage` is not the child's income.
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c && TaxKernel.K.«childReasonableWage».has c
      then min (TaxKernel.K.«childEarnings».int c) (pos (TaxKernel.K.«childReasonableWage».int c)) else TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Wages paid to the child deducted from the parent's business",
    -- s. 26-35 (1): "you can only deduct so much of the amount as the Commissioner considers reasonable": with
    -- `childReasonableWage` on the child the deduction stops at that amount (absent: the whole wage, as before).
    statute := "ITAA 1997 s. 8-1, s. 26-35 (1) (payments to related entities deductible only to the extent reasonable: childReasonableWage)",
    taxable := fun c _ => if TaxKernel.K.«childEmployedByParent».bool c then
      (if TaxKernel.K.«childReasonableWage».has c then min (TaxKernel.K.«childEarnings».int c) (pos (TaxKernel.K.«childReasonableWage».int c)) else TaxKernel.K.«childEarnings».int c) else 0,
    acts := [.sub TaxKernel.K.«selfEmployment» .pit] },
  -- model review, 2 Dec 2026 (key request AU adults[].wagesPaidBySpouseBusiness; X-0185ea75). s. 26-35 (1), (2) (a) (a relative
  -- is a related entity), (4). The payer's record states `relatedPartyWagesPaid` (the wage its business paid to the
  -- spouse or relative, already taken off `selfEmployment`) with `relatedPartyReasonableAmount`: the excess is added
  -- back. The recipient's record states `wagesPaidBySpouseBusiness` (part of its `wages`) with
  -- `wagesReasonableAmount`: the excess is not its assessable income.
  { key := TaxKernel.K.«relatedPartyWagesPaid», who := .adult, name := "Wage paid to a related entity above the reasonable amount: not deductible",
    statute := "ITAA 1997 s. 26-35 (1), (2) (a)",
    taxable := fun a _ => if TaxKernel.K.«relatedPartyReasonableAmount».has a then pos (TaxKernel.K.«relatedPartyWagesPaid».int a - pos (TaxKernel.K.«relatedPartyReasonableAmount».int a)) else 0,
    acts := [.add TaxKernel.K.«selfEmployment» .pit] },
  { key := TaxKernel.K.«wagesPaidBySpouseBusiness», who := .adult, name := "Wage from the spouse's business above the reasonable amount: not assessable",
    statute := "ITAA 1997 s. 26-35 (4)",
    taxable := fun a _ => if TaxKernel.K.«wagesReasonableAmount».has a then pos (TaxKernel.K.«wagesPaidBySpouseBusiness».int a - pos (TaxKernel.K.«wagesReasonableAmount».int a)) else 0,
    acts := [.sub TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«employerHousingValue», who := .adult, name := "Fringe benefits tax: housing",
    -- FBTAA s.5B(1C): type 2 aggregate / (1 - FBT rate); FBT Act s.6: "is 47%".
    -- Both 2025 and 2026: 0.47 / (1 - 0.47) = 47/53, with no rounded intermediate rate.
    -- Held official versions and hashes: jobs/ownaub/fbt-law-*.txt.
    statute := "FBTAA 1986 ss. 25-26 (non-remote residential taxable value), s. 5B(1C) (type 2 aggregate / (1 - FBT rate)), s. 66; FBT Act 1986 s. 6 (47 %)",
    taxable := fun a _ => TaxKernel.K.«employerHousingValue».int a, acts := [.levyFraction .pit .employer .central "Fringe benefits tax (housing)" 47 53] } ]

/-- genuine redundancy tax-free amounts and ETP cap: 2024-25 12,524 AUD + 6,264 AUD a year, ETP cap 245,000 AUD; 2025-26
13,100 AUD + 6,552 AUD a year, ETP cap 260,000 AUD (indexed, ITAA 1997 s. 83-170 (3), s. 82-160) -/
def rules25 : List Rule := auRules 89332 12524 6264 245000
def rules26 : List Rule := auRules 91387 13100 6552 260000

def disp25 : List DispRule := [
  { key := TaxKernel.K.«buyerConnected», name := "CGT market value substitution",
    statute := "ITAA 1997 s. 116-30 (2) (b) (capital proceeds replaced by market value when the parties did not deal at arm's length)",
    rw := connectedRw 0 false },
  { key := TaxKernel.K.«acquiredBy», name := "Cost base of a CGT asset received by gift, on death or from a spouse",
    statute := "ITAA 1997 s. 112-20 (gift: market value), s. 128-15 (4) (inherited post-CGT asset: the deceased's cost base)",
    rw := basisRw true false true },
  { key := TaxKernel.K.«donatedToCharity», name := "Gift of property to a deductible gift recipient",
    statute := "ITAA 1997 s. 116-30 (CGT event at market value), s. 30-15 item 4 (deduction of the market value of property valued over 5,000 AUD)",
    rw := charityRw false true } ]

def disp26 : List DispRule := disp25

end AuGlobal.HouseholdConcepts

namespace AuGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m
def outer (d : DatedModel) : DatedModel := outerDated rules25 rules26 disp25 disp26 d

end AuGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : AuGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : AuGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : AuGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : AuGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : AuGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : AuGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard AuGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard AuGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (AuGlobal.HouseholdConcepts.arr (AuGlobal.HouseholdConcepts.hhJ (AuGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (AuGlobal.HouseholdConcepts.num a "selfEmployment", AuGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (AuGlobal.HouseholdConcepts.arr (AuGlobal.HouseholdConcepts.hhJ (AuGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (AuGlobal.HouseholdConcepts.num a "selfEmployment", AuGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (AuGlobal.HouseholdConcepts.arr (AuGlobal.HouseholdConcepts.hhJ (AuGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (AuGlobal.HouseholdConcepts.num a "selfEmployment", AuGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end
