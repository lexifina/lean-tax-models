import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import DeTax.Params
import DeGlobal.Y2026.Social
import DeGlobal.Y2026.Pit.Years
import DeGlobal.Cover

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
  | fundedPension (ceiling : Int)
  | occupationalCapital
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

def ordinaryPensionTermination (person : Json) : Bool :=
  let eligibility := person.getObjValD "terminationPaymentQualifiesForRelief"
  -- EStG §§19(1) Nr.1,24 Nr.1(a),32a: ordinary compensation remains employment income alongside a statutory pension.
  num person "pension" > 0 && (!has person "age" || num person "age" ≥ 18) && num person "wages" ≥ 0 &&
    (flag person "terminationPaymentNoRelief" || eligibility == .null || eligibility == Json.bool false)

/-- The restricted EStG §§9a,24,32a,34 termination-payment assessment
requires one adult and no other relevant concept or coverage facts. -/
def simpleTermination (args : List String) (g : CanonGlobal) (person : Json) (allowOrdinaryPension : Bool := false) : Bool :=
  let h := hhJ g
  (g.year == 2025 || g.year == 2026) && (arr h "adults").length == 1 &&
    (arr h "children").isEmpty && !(flag h "married") &&
    ((num person "age" < 65 && num person "pension" == 0) ||
      (allowOrdinaryPension && ordinaryPensionTermination person)) && num person "wages" >= 0 &&
    -- EStG §§9a,24 Nr.1(a),34(1): ordinary business profit does not consume the employee allowance.
    (num person "selfEmployment" <= 0 || flag person "terminationPaymentQualifiesForRelief") &&
    num person "progressionIncome" == 0 && num person "deProgressionIncome" == 0 &&
    -- EStG §§32d(2) Nr.1, 34(1): qualifying net interest is part of the remaining ordinary income.
    (num person "tariffInterest" == 0 || (num person "tariffInterest" > 0 &&
      num person "tariffInterestExpenses" ≥ 0 && flag person "terminationPaymentQualifiesForRelief" &&
      !(flag person "terminationPaymentNoRelief"))) && !(flag person "voluntaryGkvNoSickPay") &&
    !(has person "businessRevenue") &&
    -- EStG §§8(2),19(1) Nr.1,34(1): shares and assessed housing already entered ordinary wages.
    num person "employerHousingValue" >= 0 &&
    !(["retirementLumpSum", "employerPensionContribution",
       "carListPrice", "companyCarListPrice", "farmIncome"].any fun k => num person k != 0) &&
    -- EStG §§20(1) Nr.1,7,32d(1),34(1): ordinary private dividends and bank interest share the separate capital assessment.
    num h "interest" ≥ 0 && num h "dividends" ≥ 0 && num h "capitalGains" == 0 &&
    !(args.contains "--32d6") &&
    num h "charitable" == 0 && num h "pensionContributions" == 0 &&
    g.incomes.isEmpty && g.disposals.isEmpty &&
    !(args.any fun arg => arg.startsWith "--kist=")

private def ordinaryEmploymentScope (args : List String) (g : CanonGlobal) (person : Json) : CanonGlobal :=
  let home := hhJ g
  let eligibility := person.getObjValD "terminationPaymentQualifiesForRelief"
  -- EStG §§19,20(2),24 Nr.1(a),32d(1),34(1): separately taxed gains do not
  -- establish extraordinary compensation or remove ordinary employment income.
  -- Scope-only view: retain every disposal in the actual assessment and ledger.
  -- Official annual 2025/2026 words and hashes: jobs/owndeb/X-d2dd2cad-law.json.
  let separateDisposals := !g.disposals.isEmpty &&
    g.disposals.all (fun d => DeGlobal.isAbgeltung d && d.gain >= 0)
  if num home "capitalGains" >= 0 && (num home "capitalGains" > 0 || separateDisposals) &&
      (g.disposals.isEmpty || separateDisposals) && !(args.contains "--32d6") &&
      (flag person "terminationPaymentNoRelief" || eligibility == .null || eligibility == Json.bool false)
  then
    let scope := withHh g (setI home "capitalGains" 0)
    { scope with disposals := [] }
  else g

/-- EStG §§19,24 Nr.1(a),32a: "Eine Abfindung ist in voller Höhe
einkommensteuerpflichtig" (official NRW guidance, effective treatment from
2025; SHA256 410927f3e9a4b05a1be8d41556f2785084145c067f379c50bcd10c5f9523ccc1).
No §34 relief: allow the stated rent/self-employment mix while keeping the
confirmed regular-income contribution assessment separate. Both year keys;
existing §9a allowance is applied once by the employment-income assessment. -/
def ordinaryTerminationSupported (args : List String) (g : CanonGlobal) (person : Json) : Bool :=
  num person "selfEmployment" >= 0 &&
  (!(flag person "voluntaryGkvNoSickPay") ||
    (flag person "voluntaryGkvAssessedIncomeComplete" &&
     flag person "voluntaryGkvEvenMonthlyIncome" && flag person "voluntaryGkvFundSupplementKnown")) &&
  -- EStG §§19,24 Nr.1(a),32a: retain car pay and compensation in the
  -- ordinary assessment; §32d(6) does not remove employment income.
  simpleTermination (args.filter (· != "--32d6")) (ordinaryEmploymentScope args g person)
    (setI (setI ((person.setObjVal! "selfEmployment" (toJson (0 : Int))).setObjVal!
      "voluntaryGkvNoSickPay" (Json.bool false)) "carListPrice" 0) "companyCarListPrice" 0) (allowOrdinaryPension := true)

/-- EStG §§24 Nr.1(a),32a,34(1),(2) Nr.2: receiving compensation alone
does not establish extraordinary concentration. -/
def isolatedTermination (args : List String) (g : CanonGlobal) (person : Json) : Bool :=
  -- EStG §§24 Nr.1(a),32a,34(1),(2) Nr.2: ordinary professional profit does not establish extraordinary compensation.
  let profit := num person "selfEmployment"
  (profit == 0 || (profit > 0 && num (hhJ g) "interest" == 0 && num (hhJ g) "dividends" == 0)) &&
    simpleTermination args (ordinaryEmploymentScope args g person) (setI person "selfEmployment" 0) && num person "terminationPayment" > 0 &&
    num (hhJ g) "rentalIncome" == 0 &&
    ["wages", "employeeShareBenefit", "employerHousingValue"].all (fun key => num person key == 0)

/-- EStG §34(1): isolated separately assessed adults keep their own payment.
The model must independently verify that a supplied car does not change PIT. -/
def simpleSeparateTerm (args : List String) (g : CanonGlobal) : Bool :=
  let h := hhJ g
  let persons := arr h "adults"
  (g.year == 2025 || g.year == 2026) && persons.length == 2 &&
    (!(flag h "married") || args.contains "--separate") && (arr h "children").isEmpty &&
    -- EStG §32d(6): with zero capital income (required below), the application is neutral.
    !(args.any fun arg => arg.startsWith "--kist=") &&
    num h "interest" == 0 && num h "dividends" == 0 && num h "capitalGains" == 0 &&
    num h "rentalIncome" == 0 && num h "charitable" == 0 && num h "pensionContributions" == 0 &&
    g.incomes.isEmpty && g.disposals.isEmpty && persons.all (fun a =>
      num a "age" < 65 && num a "wages" ≥ 0 && num a "selfEmployment" == 0 && num a "pension" == 0 &&
      num a "progressionIncome" == 0 && num a "deProgressionIncome" == 0 && num a "tariffInterest" == 0 &&
      num a "disabilityDegree" == 0 && !(flag a "voluntaryGkvNoSickPay") && !(has a "businessRevenue") &&
      (!has a "companyCarListPrice" || a.getObjValD "companyCarListPrice" == toJson (0 : Int)) &&
      !( ["retirementLumpSum", "employerPensionContribution", "employeeShareBenefit", "employerHousingValue", "farmIncome"].any fun k => num a k != 0))

/-- EStG §§20(2),(9),32d(1),34(1): a gain already assessed at the separate rate
is not an extraordinary employment receipt. One positive, whole-euro private gain,
no other capital receipts, losses, elections or overlapping representations. -/
def separateGainWithCompensation (g : CanonGlobal) (person : Json) : Option Int := do
  let h := hhJ g
  if !(flag person "terminationPaymentQualifiesForRelief") || flag person "terminationPaymentNoRelief" ||
      num person "wages" != 0 || num person "selfEmployment" < 0 || num h "interest" != 0 || num h "dividends" != 0 then none else
  if g.disposals.isEmpty then
    let amount := num h "capitalGains"
    if amount > 0 && h.getObjValD "capitalGains" == toJson amount then some amount else none
  else
    let [sale] := g.disposals | none
    let [raw] := arr g.raw "disposals" | none
    let ordinary := match raw with
      | .obj fields => fields.toList.all (fun field =>
        ["id", "kind", "listed", "proceeds", "cost", "costs", "heldMonths", "acquiredYear", "stakeBp", "person", "deMaxStakeLastFiveYearsBp"].contains field.1)
      | _ => false
    let whole := ["proceeds", "cost", "costs"].all (fun key => (!has raw key || raw.getObjValD key == toJson (num raw key)) && num raw key >= 0)
    -- §17(1): “innerhalb der letzten fünf Jahre … zu mindestens 1 Prozent”.
    let maxStake := if has raw "deMaxStakeLastFiveYearsBp" then num raw "deMaxStakeLastFiveYearsBp" else sale.stakeBp
    if ordinary && whole && has raw "proceeds" && has raw "cost" && has raw "stakeBp" &&
        num h "capitalGains" == 0 && sale.kind == .listedShares && sale.person == 0 && sale.acquiredYear > 2008 &&
        sale.acquiredYear <= g.year && sale.stakeBp >= 0 && maxStake >= sale.stakeBp && maxStake < 100 && sale.gain > 0 then some sale.gain else none

def ordinaryCarWages? (person : Json) : Option Json :=
  let price := num person (if has person "carListPrice" then "carListPrice" else "companyCarListPrice")
  if price == 0 then some person else
  let ordinary := price > 0 &&
    (!(has person "carListPrice" && has person "companyCarListPrice") || num person "carListPrice" == num person "companyCarListPrice") &&
    -- EStG §8(2) S.2: 1 % rule applies to all combustion-engine cars (petrol, diesel, combustion).
    ["", "petrol", "diesel", "combustion"].contains (str person "carFuelType") &&
    (match person with
      | .obj fields => fields.toList.all (fun field => !field.1.startsWith "car" || ["carFuelType", "carListPrice", "companyCarListPrice", "carCommuteKm", "carEmployeeContribution"].contains field.1)
      | _ => false) && num person "carCommuteKm" == 0 && num person "carEmployeeContribution" == 0
  if !ordinary then none else
    let value := DeGlobal.Cover.carBenefit (setI person "carListPrice" price)
    some (addI (setI (setI person "carListPrice" 0) "companyCarListPrice" 0) "wages" value)

def runAct (m : GlobalModel) (args : List String) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :=
  let g := st.g
  let h := hhJ g
  let ai := if r.who == .adult then i else 0
  match a with
  | .occupationalCapital =>
    if g.year != 2025 && g.year != 2026 then
      let taxable := pos (x - pos (102 - pos (num person "pension")))
      let next := withHh g (addI h "rentalIncome" taxable)
      { st with g := next, out := st.out ++ delta m args g next .pit r.name r.statute taxable }
    else if (has person "retirementLumpSumFullyTaxExemptFunded" && !flag person "retirementLumpSumFullyTaxExemptFunded") ||
        flag person "retirementLumpSumSpecialTreatment" then st else
    -- EStG §22 Nr.5 Satz 1: the ordinary payment belongs to its recipient, not to a joint rental pool.
    let next := withHh g (mapIdx h "adults" ai (fun adult => setI adult "deOrdinaryOccupationalCapital" x))
    { st with g := next, out := st.out ++ delta m args g next .pit r.name r.statute x }
  | .fundedPension ceiling =>
    -- EStG §3 Nr.63: “8 Prozent”; SvEV §1(1) Nr.9: “insgesamt 4 Prozent”.
    if (g.year != 2025 && g.year != 2026) || person.getObjValD "deCurrentServicePensionQualified" == Json.bool false then st else
    let taxable := pos (x - ceiling * 8 / 100)
    let insurable := pos (x - ceiling * 4 / 100)
    if insurable == 0 then st else
    let next := withHh g (mapIdx h "adults" ai fun adult =>
      setI (addI adult "wages" taxable) "dePensionPayrollOnly" (insurable - taxable))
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
    let carPerson := if r.key == "terminationPayment" && field == "rentalIncome" && n == 5 &&
        (g.year == 2025 || g.year == 2026) && (arr h "adults").length == 1 &&
        flag person "terminationPaymentQualifiesForRelief" && !(flag person "terminationPaymentNoRelief")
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
    let scope := if separateGain.isSome then withHh { g with disposals := [] } (setI h "capitalGains" 0) else g
    let simple := r.key == "terminationPayment" && field == "rentalIncome" && n == 5 &&
      simpleTermination args scope person
    let basePit := (m.computeGlobal args g).pit
    let unit := ((arr (basePit.getObjValD "detail") "units").getD 0 Json.null)
    let remaining := num unit "zvE"
    -- EStG §9a sentence 1 no.1(a): deduct only the allowance unused by wages/shares.
    let baseMember := (arr unit "members").getD 0 Json.null
    let unused := pos (DeTax.P.arbeitnehmerPausch - num baseMember "werbungskosten_19")
    let eligible := pos (x - unused)
    let fifth := (if remaining < 0 then pos (remaining + eligible) else eligible) / 5
    let added := if remaining < 0 then fifth - remaining else fifth
    let target := if remaining < 0 then fifth else remaining + fifth
    let probe := withHh g (addTo h ai field added)
    let probePit := (m.computeGlobal args probe).pit
    let probeUnit := ((arr (probePit.getObjValD "detail") "units").getD 0 Json.null)
    -- EStG §32d(1),(6): separately taxed interest stays in the baseline;
    -- only the incremental ordinary tariff is multiplied under §34(1).
    let corrected := 5 * (num probePit "incomeTax" - num basePit "incomeTax")
    -- SolzG §§3(3),4: solidarity on the corrected tariff, not on one fifth.
    -- The official BMF 2025 PAP fixes the 2025 allowance; 2026 uses its own parameters.
    let p26 := DeTax26.ypFor 2026
    let threshold := if g.year == 2026 then p26.soliFreigrenze false else DeTax.P.soliFreigrenze false
    let rate := if g.year == 2026 then p26.soliRate else DeTax.P.soliRate
    let marginal := if g.year == 2026 then p26.soliMilderung else DeTax.P.soliMilderung
    -- SolzG §§3,4: combine tariff and separate-capital solidarity before
    -- cent and ledger rounding, then subtract the baseline solidarity.
    let baseTariff := num unit "tariffTax_32a"
    let sparer := if g.year == 2026 then p26.sparerPausch else DeTax.P.sparerPausch
    let capitalRate := if g.year == 2026 then p26.abgeltungBp else DeTax.P.abgeltungBp
    let capitalTaxCents := (100 * pos (num h "interest" + num h "dividends" + separateGain.getD 0 - sparer) * capitalRate) / 10000
    let soliWithCapital (v : Int) : Int :=
      ((if v > threshold then min (rate * 100 * v) (marginal * 100 * (v - threshold)) else 0) +
        rate * capitalTaxCents) / 1000
    -- SolzG §§3–4: reconcile the rounded disposal increment to the annual ledger
    -- before adding the §34 difference. Do not tax the underlying gain twice.
    let gainLedgerDiff := if g.disposals.isEmpty then 0 else match separateGain with
      | none => 0
      | some gain =>
        let annual := withHh { g with disposals := [], raw := g.raw.setObjVal! "disposals" (.arr #[]) } (setI h "capitalGains" gain)
        pitOf (chargesOf m args annual) - pitOf (chargesOf m args g)
    let correctedWithSoli := gainLedgerDiff + corrected + divR .halfUp (soliWithCapital (baseTariff + corrected)) 100 -
      divR .halfUp (soliWithCapital baseTariff) 100
    -- EStG §34(1) S.2: separately assessed co-owners each use their own
    -- remaining zvE; rental income is split equally among adults.
    let nAdults := (arr h "adults").length
    let singleRental := if nAdults ≥ 2 then num h "rentalIncome" / nAdults else num h "rentalIncome"
    let singleH := setI (h.setObjVal! "adults" (Json.arr #[person])) "rentalIncome" singleRental
    let singleG := withHh g singleH
    let singleBase := (m.computeGlobal args singleG).pit
    let singleUnit := ((arr (singleBase.getObjValD "detail") "units").getD 0 Json.null)
    let singleRemaining := num singleUnit "zvE"
    let singleMember := ((arr singleUnit "members").getD 0 Json.null)
    let unusedAllowance := pos (DeTax.P.arbeitnehmerPausch - num singleMember "werbungskosten_19")
    let eligible := pos (x - unusedAllowance)
    let singleFifth := (if singleRemaining < 0 then pos (singleRemaining + eligible) else eligible) / 5
    let added := if singleRemaining < 0 then singleFifth - singleRemaining else singleFifth
    let singleTarget := if singleRemaining < 0 then singleFifth else singleRemaining + singleFifth
    let singleProbe := withHh singleG (addTo singleH 0 "rentalIncome" added)
    let singlePit := (m.computeGlobal args singleProbe).pit
    let singleProbeUnit := ((arr (singlePit.getObjValD "detail") "units").getD 0 Json.null)
    let singleCorrected := 5 * (num singlePit "incomeTax" - num singleBase "incomeTax")
    -- SolzG §§3,4: compare full assessed tariff including ordinary income.
    let singleBaseTax := num singleBase "incomeTax"
    let singleSoli (v : Int) : Int := if v > threshold then
      min (rate * 100 * v) (marginal * 100 * (v - threshold)) / 1000 else 0
    let singleTotal := singleCorrected + divR .halfUp (singleSoli (singleBaseTax + singleCorrected)) 100 -
      divR .halfUp (singleSoli singleBaseTax) 100
    let carNeutral := pitOf (chargesOf m args singleG) == jsonIncomeTax singleBase &&
      pitOf (chargesOf m args singleProbe) == jsonIncomeTax singlePit
    -- EStG §§19,24,32a: if §34 relief is confirmed inapplicable, the
    -- ordinary tariff applies; §9a supplies the remaining wage allowance.
    let eligibility := person.getObjValD "terminationPaymentQualifiesForRelief"
    -- EStG §§19,24 Nr.1(a): compensation is taxable at ordinary tariff;
    -- absent relief flag = no relief = same as explicit false.
    let ordinary := r.key == "terminationPayment" && (flag person "terminationPaymentNoRelief" ||
      ((arr h "adults").length == 1 && eligibility != Json.bool true) ||
      (isolatedTermination args g person && eligibility != Json.bool true))
    -- EStG §§19,24,9a: add gross taxable compensation to employment income;
    -- its own assessment supplies the unused allowance and keeps regular SSC unchanged.
    let ordinaryG := withHh g (mapIdx h "adults" ai (fun a =>
      setI a "deOrdinaryTerminationIncome" (num a "deOrdinaryTerminationIncome" + x)))
    let ordinaryTax := pitOf (chargesOf m args ordinaryG) - pitOf (chargesOf m args g)
    -- EStG §34(1) S.2: separately assessed co-owners with shared rental
    -- income use each person's own zvE; accept when only rentalIncome differs.
    let separateRentalOk := simpleSeparateTerm args g ||
      (num h "rentalIncome" != 0 && simpleSeparateTerm args (withHh g (setI h "rentalIncome" 0)))
    let separate := r.key == "terminationPayment" && field == "rentalIncome" && n == 5 &&
      separateRentalOk && num singleProbeUnit "zvE" == singleTarget && carNeutral
    let t := if ordinary then (if ordinaryTerminationSupported args g person then ordinaryTax else 0)
      else if separate then singleTotal
      else if simple && num probeUnit "zvE" == target then correctedWithSoli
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
    if g.year == 2026 then
      -- EStG §§ 26 (1)-(2), 26a (1), 24b (3), 31 S. 4, 32 (6) S. 1; SGB XI § 55 (3); RBStV § 2 (1):
      -- In 2026, married separate assessment is applied directly in Y2026/PitLine.lean (`pitLine26` passes
      -- `--separate` to DeTax26) on the single household dwelling, preserving both parents' child status,
      -- half child allowances, no § 24b relief, and one Rundfunkbeitrag per dwelling.
      st
    else
      match arr h "adults" with
      | a0 :: a1 :: _ =>
        let g1 := withHh g ((h.setObjVal! "adults" (Json.arr #[a0])).setObjVal! "married" (Json.bool false))
        let g2 := soloLine g a1
        { st with out := st.out ++ deltaCs (chargesOf m args g1 ++ chargesOf m args g2) (chargesOf m args g) r.name r.statute x }
      | _ => st
  | .levy o br lv name rate =>
    -- EStG §40a(2): the flat wage tax follows the existing equal-monthly-pay
    -- convention; round monthly to cents and the annual charge to euros.
    let t := if r.key == "minijobFlatTax" then
      DeGlobal.Social.minijobAmount { name := name, sched := Schedule.flat rate } x
      else bp x rate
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
    ordinary && num person "wages" == 0 && num person "selfEmployment" <= 0 &&
      (num person "selfEmployment" == 0 || !has person "deCurrentTradeLossFullyDeductible" || flag person "deCurrentTradeLossFullyDeductible"))

def jointCurrentLoss (h : Json) : Bool :=
  let persons := arr h "adults"
  persons.any (fun person => num person "selfEmployment" < 0) && plainCompensationPeople persons

/-- EStG §§8(2),19,26b,34: use the same remuneration in the joint compensation comparison. -/
def jointCarAssessment (g : CanonGlobal) : CanonGlobal :=
  let h := hhJ g
  let persons := arr h "adults"
  if !(flag h "married") || persons.length != 2 then g else
  match persons.mapM ordinaryCarWages? with
  | some adjusted => if adjusted == persons then g else withHh g (h.setObjVal! "adults" (.arr adjusted.toArray))
  | none => g

def jointTerminationScope (args : List String) (g : CanonGlobal) : Bool :=
  let g := jointCarAssessment g
  let h := hhJ g
  let scopeAdults := if jointCurrentLoss h then (arr h "adults").map (fun person => setI person "selfEmployment" 0)
    else arr h "adults"
  let ordinaryScope := (h.setObjVal! "married" (Json.bool false)).setObjVal! "adults" (.arr scopeAdults.toArray)
  flag h "married" && !(args.contains "--separate") && str h "assessmentUnit" != "separate" &&
    simpleSeparateTerm args (withHh g ordinaryScope) &&
    (arr h "adults").all (fun person => num person "terminationPayment" >= 0 && num person "carListPrice" == 0)

/-- EStG §34(1),(2) Nr.2: relief requires extraordinary compensation, including
concentration of income; receipt of a termination payment alone does not establish it. -/
def jointTerminationRelief (person : Json) : Bool :=
  flag person "terminationPaymentQualifiesForRelief" && !(flag person "terminationPaymentNoRelief")

/-- EStG §§26b,34(1) sentences 1–3: "auf alle im Veranlagungszeitraum
bezogenen außerordentlichen Einkünfte"; spouses' income "zusammengerechnet".
BMF LStH2025 official §§26b/34, SHA256 6bbbb55207f54bea1ae1eac4d71bf9bbdde6b24876e288ff19471761297c8ced /
f8a17b9f2d616de7e3286fcc23391b6499c36ffe05e8929e2d780da291a71c94.
One joint compensation assessment; §9a uses each adult's remaining allowance,
§10c is already in the baseline; §32a(5) and SolzG §§3–4 use joint parameters.
Both 2025 and 2026 reuse their existing statutory tariff and surcharge figures. -/
def jointTermination (m : GlobalModel) (args : List String) (st : St) (r : Rule) : Option (List Charge) :=
  if r.key != "terminationPayment" then none else
  let g := jointCarAssessment st.g
  let h := hhJ g
  let persons := arr h "adults"
  if !(persons.any (fun person => num person r.key > 0)) ||
      !(jointTerminationScope args g) then none else
  let ordinaryGross := isum (persons.map (fun person => if jointTerminationRelief person then 0 else num person r.key))
  let ordinaryH := if ordinaryGross == 0 then h else h.setObjVal! "adults" (Json.arr (persons.map (fun person =>
    if jointTerminationRelief person then person else addI person "deOrdinaryTerminationIncome" (num person r.key))).toArray)
  let ordinaryG := withHh g ordinaryH
  let assessed := m.computeGlobal args ordinaryG
  let base := assessed.pit
  let units := arr (base.getObjValD "detail") "units"
  let unit := units.getD 0 Json.null
  let members := arr unit "members"
  if units.length != 1 || !(flag unit "joint") || members.length != persons.length then none else
  let ordinaryCharges := if ordinaryGross == 0 then [] else Id.run do
    let initial := m.computeGlobal args g
    let tax := num base "incomeTax" - num initial.pit "incomeTax"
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
      pos (num a "terminationPayment" - pos (DeTax.P.arbeitnehmerPausch - num b "werbungskosten_19")) else 0))
  let remaining := num unit "zvE"
  let fifth := (if remaining < 0 then pos (remaining + eligible) else eligible) / 5
  let added := if remaining < 0 then fifth - remaining else fifth
  let target := if remaining < 0 then fifth else remaining + fifth
  let probe := (m.computeGlobal args (withHh g (addI ordinaryH "rentalIncome" added))).pit
  let probeUnit := (arr (probe.getObjValD "detail") "units").getD 0 Json.null
  if num probeUnit "zvE" != target then none else
  let baseTax := num base "incomeTax"
  let extraTax := 5 * (num probe "incomeTax" - baseTax)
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
  let persons := arr home "adults"
  let stripped := (home.setObjVal! "married" (.bool false)).setObjVal! "adults"
    (.arr ((persons.map (fun person => setI person "selfEmployment" 0)).toArray))
  (!flag home "married" || args.contains "--separate" || str home "assessmentUnit" == "separate") &&
    -- EStG §§19,24 Nr.1(a),26a(1),32a,34: each recipient's own eligibility governs, also without a loss.
    plainCompensationPeople persons true && persons.all (fun person => num person "terminationPayment" >= 0) &&
    simpleSeparateTerm args (withHh g stripped)

def ordinarySeparateAssessment (year : Int) (args : List String) (home : Json) : Option (Json × Int) := do
  guard ((year == 2025 || year == 2026) && (!flag home "married" || args.contains "--separate"))
  guard (!(args.contains "--gettsim-compat" || args.contains "--g-tariff"))
  let .obj fields := home | none
  guard (fields.toList.all fun (key, value) => ["id", "year", "married", "adults", "dividends", "interest", "rentalIncome"].contains key ||
    (key == "assessmentUnit" && value == .str "separate") ||
    value == .null || value == toJson (0 : Int) || value == .bool false || value == .arr #[])
  let persons := arr home "adults"
  let rent := num home "rentalIncome"
  guard (rent ≥ 0)
  guard (persons.length == 2 && plainCompensationPeople persons true && num home "dividends" ≥ 0 && num home "interest" ≥ 0)
  guard (persons.all fun person => ((18 ≤ num person "age" && num person "age" < 65) ||
    (rent > 0 && num person "terminationPayment" == 0 && !has person "age")) && num person "selfEmployment" == 0 &&
    num person "pension" == 0 && num person "terminationPayment" ≥ 0 && !flag person "terminationPaymentQualifiesForRelief")
  let gross := (persons.map (fun person => num person "terminationPayment")).sum
  guard (gross > 0)
  -- EStG §§19,21,24 Nr.1(a),25(1),32a: each recipient keeps their own compensation and existing share of rent.
  return (home.setObjVal! "adults" (.arr (persons.map fun person =>
    setI person "deOrdinaryTerminationIncome" (num person "terminationPayment")).toArray), gross)

def separateCompensation (m : GlobalModel) (args : List String) (g : CanonGlobal) (r : Rule) : Option (List Charge) :=
  if r.key != "terminationPayment" then none else
  if let some (assessed, gross) := if g.incomes.isEmpty && g.disposals.isEmpty then
      ordinarySeparateAssessment g.year args (hhJ g) else none then
    some (delta m args g (withHh g assessed) .pit "Entlassungsentschädigung ohne Tarifermäßigung"
      "EStG §§9a,19,20,24 Nr.1(a),32a,32d: Einzelveranlagung" gross)
  else if !separateCompensationScope args g then none else
  let home := hhJ g
  some ((arr home "adults").flatMap fun person =>
    let amount := num person r.key
    if amount == 0 then [] else
    let single := (home.setObjVal! "married" (.bool false)).setObjVal! "adults" (.arr #[person])
    let base := withHh g single
    if jointTerminationRelief person then
      (runAct m args r 0 person amount { g := base } (.spread "rentalIncome" 5)).out
    else
      let assessed := withHh base (mapIdx single "adults" 0 (fun adult => addI adult "deOrdinaryTerminationIncome" amount))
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
  if rs.isEmpty && ds.isEmpty then m else
  { m with
    families := m.families ++ [family m rs ds],
    unsupported := fun args g => m.unsupported args g ++
      (if (g.year == 2025 || g.year == 2026) && (arr (hhJ g) "adults").any (fun person =>
          num person "retirementLumpSum" > 0 && !has person "retirementLumpSumFullyTaxExemptFunded" &&
          !flag person "retirementLumpSumSpecialTreatment") then
        ["Occupational capital: ordinary contract and entirely tax-exempt contributions assumed; confirm the provider's funding classification"] else []) ++
      (if (g.year == 2025 || g.year == 2026) && (arr (hhJ g) "adults").any (fun person =>
          num person "retirementLumpSum" > 0 && ((has person "retirementLumpSumFullyTaxExemptFunded" &&
          !flag person "retirementLumpSumFullyTaxExemptFunded") || flag person "retirementLumpSumSpecialTreatment")) then
        ["Occupational capital tax undetermined: mixed or nonqualifying funding, transferred benefits or special settlement need a separate provider classification"] else []) ++
      (if (g.year == 2025 || g.year == 2026) && (arr (hhJ g) "adults").any (fun person =>
          num person "employerPensionContribution" > 0 && person.getObjValD "deCurrentServicePensionQualified" != Json.bool true) then
        ["Employer pension funding: assumes eligible current-service funding from first employment unless explicitly denied; nonqualifying plans, catch-up, termination and elections not determined"] else []) ++
      (if (arr (hhJ g) "adults").any (fun person => num person "terminationPayment" > 0 &&
          (separateGainWithCompensation g person).isSome) && (arr g.raw "disposals").any (fun sale => !has sale "deMaxStakeLastFiveYearsBp") then
        ["Private share gain with compensation: stated stake used for the five-year §17 test; prior material holdings not determined"] else []) ++
      (if flag (hhJ g) "married" && !(args.contains "--separate") && str (hhJ g) "assessmentUnit" != "separate" &&
          (arr (hhJ g) "adults").any (fun a => num a "terminationPayment" > 0) &&
          (arr (hhJ g) "adults").any (fun a => num a "selfEmployment" < 0) then
        if !(jointTerminationScope args g) then ["Joint compensation with a business loss: current offset or eligible joint assessment not determined"]
        else if (arr (hhJ g) "adults").any (fun a => num a "selfEmployment" < 0 && !has a "deCurrentTradeLossFullyDeductible") then
          ["Joint compensation: selfEmployment is treated as currently deductible net income; restricted losses and carryforwards not determined"] else [] else []) ++
      (if (arr (hhJ g) "adults").any (fun person => isolatedTermination args g person &&
          !(flag person "terminationPaymentNoRelief") &&
          !([Json.bool true, Json.bool false].contains (person.getObjValD "terminationPaymentQualifiesForRelief"))) then
        ["Single assessment uses the ordinary tariff: extraordinary compensation and concentration under EStG §34 have not been confirmed"] else []) ++
      (if (arr (hhJ g) "adults").length == 1 && (arr (hhJ g) "adults").any (fun person =>
          num person "terminationPayment" > 0 && flag person "terminationPaymentNoRelief" && flag person "terminationPaymentQualifiesForRelief") then
        ["Conflicting single termination-payment eligibility facts: preferential treatment not applied"] else []) ++
      (if jointTerminationScope args g && (arr (hhJ g) "adults").any (fun a => num a "terminationPayment" > 0 &&
          !(flag a "terminationPaymentNoRelief") && !([Json.bool true, Json.bool false].contains (a.getObjValD "terminationPaymentQualifiesForRelief"))) then
        ["Joint assessment uses the ordinary tariff: extraordinary compensation and concentration under EStG §34 have not been confirmed"] else []) ++
      (if jointTerminationScope args g && (arr (hhJ g) "adults").any (fun a => num a "terminationPayment" > 0 &&
          flag a "terminationPaymentNoRelief" && flag a "terminationPaymentQualifiesForRelief") then
        ["Conflicting joint termination-payment eligibility facts: ordinary tariff used"] else []) ++
      (if separateCompensationScope args g && (arr (hhJ g) "adults").any (fun person => num person "terminationPayment" > 0 &&
          !(flag person "terminationPaymentNoRelief") && !([Json.bool true, Json.bool false].contains (person.getObjValD "terminationPaymentQualifiesForRelief"))) then
        ["Separate compensation: ordinary tariff for the recipient whose extraordinary eligibility is not confirmed"] else []) ++
      (if separateCompensationScope args g && (arr (hhJ g) "adults").any (fun person => num person "terminationPayment" > 0 &&
          flag person "terminationPaymentNoRelief" && flag person "terminationPaymentQualifiesForRelief") then
        ["Conflicting separate termination-payment eligibility facts: ordinary tariff used for this recipient"] else []) ++
      (if separateCompensationScope args g && jointCurrentLoss (hhJ g) then
        ["Separate compensation: selfEmployment is current deductible net income, not a restricted loss or carryforward"] else []) ++
      (if !(jointTerminationScope args g) && (arr (hhJ g) "adults").any (fun a => (flag a "terminationPaymentNoRelief" ||
          ((arr (hhJ g) "adults").length == 1 && a.getObjValD "terminationPaymentQualifiesForRelief" == Json.bool false)) &&
          num a "terminationPayment" > 0 && !(ordinaryTerminationSupported args g a)) && !separateCompensationScope args g then
        ["Ordinary termination-payment assessment not determined for the supplied income, coverage or household mix"] else []) ++
      (if (arr (hhJ g) "adults").any (fun a => has a "carListPrice" && has a "companyCarListPrice" &&
          num a "carListPrice" != num a "companyCarListPrice") then
        ["Conflicting car list-price aliases: carListPrice used; multiple cars not determined"] else []) }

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

/-! ## Optional transfer-record rewrites -/

structure TransferRule where
  key : String
  name : String
  statute : String
  rw : CanonGlobal → List Json → List Json

/-- Apply each qualifying transfer fact to the records of one estate or donor. -/
def transferFamily (m : GlobalModel) (ts : List TransferRule) : Family :=
  { name := "transfer concepts (optional inputs)", covers := [], run := fun args g _ =>
    let xs := arr g.raw "transfers"
    let used := ts.filter (fun r => xs.any (fun j => has j r.key))
    -- f29 correction (2026-11-26): no rewrite when the base model reads no transfer of the line (flat line without
    -- `schema`): the rewritten list was taxed against nothing. Same change in cover/CXH/bin/engine.lean.
    if g.entity == .company || used.isEmpty || g.transfers.length != xs.length then [] else
      let ys := ts.foldl (fun acc r => if acc.any (fun j => has j r.key) then r.rw g acc else acc) xs
      if ys == xs then [] else
        let g1 := { g with transfers := ys.map parseTransfer }
        let g' := { g1 with raw := g.raw.setObjVal! "transfers" (Json.arr ys.toArray) }
        delta m args g g' .every (String.intercalate ", " (used.map (·.name)))
          (String.intercalate "; " (used.map (·.statute))) 0 }

def wrapTransfer (ts : List TransferRule) (m : GlobalModel) : GlobalModel :=
  if ts.isEmpty then m else { m with families := m.families ++ [transferFamily m ts] }

def wrapTransferDated (t25 t26 : List TransferRule) (d : DatedModel) : DatedModel :=
  let d' := { d with base := wrapTransfer t25 d.base }
  { d' with years := d.years.map (fun m =>
      if (m.year.toNat?.getD 2026) >= 2026 then wrapTransfer t26 m else wrapTransfer t25 m) }

end DeGlobal.HouseholdConcepts

namespace DeGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Germany (gesetze-im-internet.de; EStG, SvEV) -/

/-! model review, 2 Dec 2026. Income stated on a child under the ordinary income keys `dividends`, `interest` or
`unearnedIncome` (before: read by no rule, so the income was untaxed; only `childInvestmentIncome` was read). One rule
set per child: the first of the three keys present leads and takes the child's whole investment income. -/
def kidKeys : List String := ["dividends", "interest", "unearnedIncome"]
def kidLead (c : Json) (k : String) : Bool := (kidKeys.find? (fun q => has c q)) == some k
def kidDiv (c : Json) : Int := max 0 (num c "dividends")
def kidOrd (c : Json) : Int := max 0 (num c "interest") + max 0 (num c "unearnedIncome")
def kidAll (c : Json) : Int := kidDiv c + kidOrd c
def kidRulesFor (k : String) : List Rule := [
  { key := k, who := .child, name := "Kapitalerträge des Kindes (eigene Veranlagung)",
    statute := "EStG §§ 1 (1), 20 (1) Nr. 1, 7, 32d (1), (6) (das Kind ist selbst steuerpflichtig; keine Zurechnung bei den Eltern); § 20 (9) (Sparer-Pauschbetrag 1.000 EUR); AO § 39",
    taxable := fun c _ => if kidLead c k && (true) then kidAll c else 0, acts := [.own "interest+dividends"] } ]
def kidRules : List Rule := kidRulesFor "dividends" ++ kidRulesFor "interest" ++ kidRulesFor "unearnedIncome"

def deRules (bbg minijobLimit : Int) : List Rule := kidRules ++ [
  -- model review, 2 Dec 2026 (X-b0ade94e). EStG § 3 Nr. 21 (in force 1.1.2026; gesetze-im-internet.de): "Einnahmen aus
  -- nichtselbständiger Arbeit nach § 19 Absatz 1 Satz 1 Nummer 1 bis zu einer Höhe von insgesamt 24 000 Euro im Jahr, soweit
  -- die Einnahmen für vom Steuerpflichtigen ab dem Folgemonat nach Erreichen der Regelaltersgrenze gemäß § 35 Satz 2 oder
  -- § 235 SGB VI erbrachte Leistungen zufließen und der Arbeitgeber für diese Leistungen Beiträge nach ... § 172 Absatz 1
  -- ... SGB VI zu entrichten hat". Read: an employee aged 67 or more (the limit, 66 years and 2-4 months for those born
  -- 1959-60, was reached before the year), wages above the Minijob limit (a Minijob pays the flat § 172 (3) contribution, not
  -- § 172 (1)). Income tax only; contributions are unchanged. 2026 only (the 2026 list is the one with bbg 101400).
  { key := "wages", who := .adult, name := "Aktivrente: steuerfreier Arbeitslohn nach Erreichen der Regelaltersgrenze",
    statute := "EStG § 3 Nr. 21 (ab 1.1.2026: Arbeitslohn bis 24 000 Euro im Jahr für Leistungen nach Erreichen der Regelaltersgrenze, wenn der Arbeitgeber Beiträge nach § 172 Abs. 1 SGB VI entrichtet)",
    taxable := fun a _ => if bbg == 101400 && num a "age" ≥ 67 && num a "wages" > minijobLimit then min (num a "wages") 24000 else 0,
    acts := [.deduct], against := ["wages"] },
  { key := "assessmentUnit", who := .household, name := "Einzelveranlagung von Ehegatten",
    statute := if bbg == 101400 then
      "EStG §§ 26 (1)-(2), 26a (1), 24b (3), 31 S. 4, 32 (6) S. 1 (Einzelveranlagung von Ehegatten: Grundtarif § 32a (1), halbe Kinderfreibeträge, kein Entlastungsbetrag für Alleinerziehende); SGB XI § 55 (3) (Elterneigenschaft für beide Ehegatten); RBStV § 2 (1) (ein Rundfunkbeitrag je Wohnung)"
    else
      "EStG § 26 (1) und (2) (Ehegatten wählen zwischen Einzelveranlagung und Zusammenveranlagung), § 26a (1) (Einzelveranlagung: jedem Ehegatten sind die von ihm bezogenen Einkünfte zuzurechnen; Grundtarif, § 32a (1)); die Kinder dem ersten Ehegatten zugeordnet",
    taxable := fun h _ => if str h "assessmentUnit" == "separate" && flag h "married" then 1 else 0,
    acts := [.separate] },
  { key := "businessRevenue", who := .adult, name := "Gewinn aus Gewerbebetrieb oder selbständiger Arbeit",
    statute := "EStG § 4 (3) (Überschuss der Betriebseinnahmen über die Betriebsausgaben), §§ 15, 18; Kleinunternehmerregelung UStG § 19 betrifft nur die Umsatzsteuer",
    taxable := fun a _ => let r := num a "businessRevenue"; r - num a "businessCosts", acts := [.add "selfEmployment" .pit] },  -- EStG §2(3): Verlustausgleich (losses offset other income for PIT); SGB IV §14: social floor in Assess.lean
  -- EStG §34(1) sentence 2: taxable share remuneration enters remaining income first.
  { key := "employeeShareBenefit", who := .adult, name := "Lohnsteuer und Beiträge auf Vermögensbeteiligungen",
    statute := "EStG § 19 (1), § 3 Nr. 39 (Vermögensbeteiligungen allen Beschäftigten angeboten: 2.000 EUR im Jahr steuer- und beitragsfrei, SvEV § 1 (1) Nr. 1)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then pos (x - 2000) else x,
    acts := [.add "wages" .income] },
  -- EStG §34(1) Satz 2: assess ordinary noncash pay before comparing the remaining taxable income.
  { key := "employerHousingValue", who := .adult, name := "Wohnung vom Arbeitgeber (Sachbezug)",
    statute := "EStG § 8 (2) S. 1 (ortsübliche Miete); SvEV § 2 (4) (Wohnung mit dem ortsüblichen Mietpreis)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "terminationPayment", who := .adult, name := "Einkommensteuer auf Entlassungsentschädigung (Fünftelregelung)",
    statute := "EStG §§ 19, 24 Nr. 1 a, 34 (1) (außerordentliche Einkünfte: das Fünffache der Steuer auf ein Fünftel); keine Beiträge (Abfindung für den Verlust des Arbeitsplatzes ist kein Arbeitsentgelt, SGB IV § 14)",
    taxable := fun a _ => num a "terminationPayment", acts := [.spread "rentalIncome" 5] },
  { key := "retirementLumpSum", who := .adult, name := "Einkommensteuer auf Kapitalauszahlung der betrieblichen Altersversorgung",
    statute := "EStG § 22 Nr. 5 S. 1 (Leistungen aus Pensionsfonds, Pensionskassen und Direktversicherungen aus steuerfreien Beiträgen sind voll steuerpflichtig), § 9a S. 1 Nr. 3 (Werbungskosten-Pauschbetrag 102 EUR)",
    taxable := fun a _ => pos (num a "retirementLumpSum"), acts := [.occupationalCapital] },
  { key := "employerPensionContribution", who := .adult, name := "Laufender Arbeitgeberbeitrag zur kapitalgedeckten betrieblichen Altersversorgung",
    statute := "EStG §3 Nr.63 Satz 1; SvEV §1 Abs.1 Satz 1 Nr.9: laufende Beiträge aus dem ersten Dienstverhältnis",
    taxable := fun a _ => pos (num a "employerPensionContribution"), acts := [.fundedPension bbg] },
  { key := "companyCarListPrice", who := .adult, name := "Dienstwagen (geldwerter Vorteil)",
    statute := "EStG § 8 (2) S. 2-5, § 6 (1) Nr. 4 S. 2 (1 % des Listenpreises im Monat, 0,03 % je km; Elektro- und Hybridfahrzeuge ein Viertel oder die Hälfte); SvEV § 1",
    -- EStG §8(2): a single car represented by two field names is valued once.
    taxable := fun a _ => if has a "carListPrice" then 0 else num a "companyCarListPrice", acts := [.alias "carListPrice"] },
  { key := "minijobFlatTax", who := .adult, name := "Einheitliche Pauschsteuer bei geringfügiger Beschäftigung",
    statute := "EStG §40a(2), §40(3): gewählte einheitliche Pauschsteuer einschließlich Solidaritätszuschlag und Kirchensteuer, vom Arbeitgeber getragen",
    taxable := fun a h =>
      -- EStG §§8(2),40a(2); SGB IV §§8,14: the same car-inclusive pay sets eligibility and the tax base.
      let car := if !has a "carListPrice" && has a "companyCarListPrice" then
        setI a "carListPrice" (num a "companyCarListPrice") else a
      let remuneration := num a "wages" + DeGlobal.Cover.carBenefit car
      let y := num h "year"
      if flag a "minijobFlatTax" && (y == 0 || y == 2025 || y == 2026) && 0 < remuneration && remuneration ≤ minijobLimit then remuneration else 0,
    acts := [.levy .pit .employer .central "Einheitliche Pauschsteuer" 200] },
  { key := "farmIncome", who := .adult, name := "Einkommensteuer auf Einkünfte aus Land- und Forstwirtschaft",
    statute := "EStG § 13 (1), (3) S. 1-3 (Freibetrag 900 EUR, wenn die Summe der Einkünfte 30.700 EUR nicht übersteigt; bei Zusammenveranlagung verdoppelt auf 1.800 EUR und 61.400 EUR); Alterssicherung der Landwirte gesondert",
    taxable := fun a h =>
      let x := num a "farmIncome"
      let ads := arr h "adults"
      let joint := flag h "married" && ads.length ≥ 2 && str h "assessmentUnit" != "separate"
      let aEink := fun b => pos (num b "wages" - 1230) + num b "selfEmployment" + pos (num b "pension" - 102) + num b "farmIncome"
      if joint then
        let sumE := isum (ads.map aEink) + num h "rentalIncome"
        let isSecond := ads.length ≥ 2 && a == ads.getD 1 Json.null
        let used0 := if isSecond then min 1800 (pos (num (ads.getD 0 Json.null) "farmIncome")) else 0
        if sumE ≤ 61400 then pos (x - pos (1800 - used0)) else x
      else
        let sumE := aEink a + (if ads.length ≤ 1 then num h "rentalIncome" else num h "rentalIncome" / 2)
        if sumE ≤ 30700 then pos (x - 900) else x,
    acts := [.add "selfEmployment" .pit] },
  { key := "investmentLoanInterest", who := .household, name := "Schuldzinsen bei Einkünften aus Kapitalvermögen",
    statute := "EStG § 20 (9) S. 1 (Abzug der tatsächlichen Werbungskosten ausgeschlossen; nur der Sparer-Pauschbetrag)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [] },
  { key := "tuitionPaid", who := .household, name := "Schulgeld als Sonderausgabe",
    statute := "EStG § 10 (1) Nr. 9 (30 % des Schulgelds für ein Kind mit Kindergeld, höchstens 5.000 EUR je Kind); vom Gesamtbetrag der Einkünfte abgezogen (§ 2 (4); Kapitalerträge nach § 32d ausgenommen, § 2 (5b)); anstelle des Sonderausgaben-Pauschbetrags (§ 10c: 36 EUR, bei Zusammenveranlagung 72 EUR), soweit ihn Zuwendungen (§ 10b) nicht schon übersteigen",
    taxable := fun h _ => let n := ((arr h "children").filter (fun c => num c "age" < 25)).length; min (bp (num h "tuitionPaid") 3000) (5000 * n),
    acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent"],
    std := some (fun h _ => pos (36 * (if flag h "married" then 2 else 1) - num h "charitable")) },
  { key := "childInvestmentIncome", who := .child, name := "Kapitalertragsteuer des Kindes (eigene Veranlagung)",
    statute := "EStG §§ 1, 20, 32d (das Kind ist selbst steuerpflichtig; Sparer-Pauschbetrag 1.000 EUR, § 20 (9))",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Lohnsteuer und Beiträge des Kindes",
    statute := "EStG §§ 1, 19 (das Kind ist selbst steuerpflichtig); SGB IV § 14",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childEarnings", who := .child, name := "Arbeitslohn an das Kind als Betriebsausgabe des Elternteils",
    statute := "EStG § 4 (4) (Arbeitsverhältnis mit Angehörigen, fremdüblich vereinbart und durchgeführt)",
    taxable := fun c _ => if flag c "childEmployedByParent" then num c "childEarnings" else 0, acts := [.sub "selfEmployment" .pit] } ]

def rules25 : List Rule := deRules 96600 DeGlobal.Social.minijobAnnual
def rules26 : List Rule := deRules 101400 DeGlobal.Y2026.Social.minijobAnnual

/-- EStG § 10b (3) S. 3-4: the gift is valued at its gemeiner Wert only if its sale would not be taxable; otherwise at most
at its cost (shares and bonds, § 20 (2); land held less than ten years, § 23 (1) Nr. 1). -/
def deCharity (d : Json) : Option Json × Int :=
  let k := str d "kind"
  let taxable := k == "listedShares" || k == "unlistedShares" || k == "bonds" ||
    ((k == "realEstate" || k == "land") && has d "heldMonths" && num d "heldMonths" < 120)
  charityRw2 true (if taxable then 1 else 2) d

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Anschaffungskosten bei unentgeltlichem Erwerb",
    statute := "EStG § 20 (4) S. 6, § 23 (1) S. 3, § 17 (2) S. 5 (bei unentgeltlichem Erwerb: Anschaffung und Anschaffungskosten des Rechtsvorgängers)",
    rw := basisRw false false false },
  { key := "donatedToCharity", name := "Sachspende an eine gemeinnützige Körperschaft",
    statute := "EStG § 10b (1) (Zuwendungen bis 20 % des Gesamtbetrags der Einkünfte), (3) S. 1-4 (Sachspende aus dem Privatvermögen: keine Veräußerung; gemeiner Wert, höchstens die Anschaffungskosten, wenn die Veräußerung steuerbar wäre)",
    rw := deCharity } ]

def disp26 : List DispRule := disp25

/-! Value of an inherited family home satisfying the donor-occupancy, acquirer-use and area conditions. -/
def transfer25 : List TransferRule := [
  { key := "qualifyingHomeValue", name := "Qualifying family home value",
    statute := "ErbStG § 13 Abs. 1 Nr. 4b-4c, https://www.gesetze-im-internet.de/erbstg_1974/__13.html (inherited family home occupied by the deceased and promptly used by the heir; children and qualifying grandchildren limited to 200 square metres, continued use for ten years)",
    rw := fun _ xs => xs.map (fun j =>
      let eligible := str j "kind" == "inheritance" &&
        (str j "relation" == "spouse" || str j "relation" == "child" || str j "relation" == "grandchild")
      let cut := if eligible then min (pos (num j "qualifyingHomeValue")) (pos (num j "value")) else 0
      let j' := if cut == 0 then j else setI j "value" (num j "value" - cut)
      if cut > 0 && has j "assessed" then setI j' "assessed" (pos (num j "assessed" - cut)) else j') } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)

end DeGlobal.HouseholdConcepts
