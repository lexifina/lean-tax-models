import TaxKernel.Global
import BETax.Basic
import BeGlobal.Y2026.Pit.Basic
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

namespace BeGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
/-- CIR92 art. 171, 5°, a): the rate comes from the last earlier year
with «douze mois de revenus professionnels imposables». Law 7 April 2019
art. 2, Moniteur 3 May 2019 PDF p. 212, official held SHA256
bf9f6ce73c48d39917a146e27a584fbeaa5a1388218fe84968d42f40987fd6a7;
art. 3 applies from assessment year 2019, including income years 2025/2026.
The caller certifies that prior full year, its article-171 reference tax in cents,
and that separate assessment does not exceed the global alternative. -/
def terminationPriorFactsReady (a : Json) : Bool :=
  TaxKernel.K.«terminationPriorNormalTwelveMonthsConfirmed».bool a &&
  TaxKernel.K.«terminationPriorNormalYearTaxableIncome».has a &&
  TaxKernel.K.«terminationPriorNormalYearArt171TaxCents».has a &&
  TaxKernel.K.«terminationPriorNormalYearTaxableIncome».int a > 0 &&
  TaxKernel.K.«terminationPriorNormalYearArt171TaxCents».int a >= 0

def terminationPriorReady (a : Json) : Bool :=
  terminationPriorFactsReady a && TaxKernel.K.«terminationSeparateAssessmentFavorableConfirmed».bool a
/-- ONSS DmfA 2025/1 and 2026/3, Loi 29 June 1981 art. 38 §3duodecies:
Sigedis confirms the pension-objective excess and the employer's share of the
reference-year acquired-reserve increase; the current premium is a different base. -/
def pensionReserveReady (a : Json) : Bool :=
  TaxKernel.K.«employerPensionObjectiveExceededSigedisConfirmed».bool a &&
  TaxKernel.K.«employerPensionReserveIncreaseShareSigedisConfirmed».bool a &&
  TaxKernel.K.«employerPensionReserveIncreaseShare».has a &&
  TaxKernel.K.«employerPensionReserveIncreaseShare».int a >= 0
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
  /-- taxed separately at the certified article-171 rate of the last qualifying prior year -/
  | average (name : String)
  deriving Inhabited

/-- L058/L057 (reviewer D5 2026-12-12, as D4 for the other copies): a rule's `key` and an act's `field` / `key` are declared
input keys (`TaxKernel.K`), not Strings: a misspelt or undeclared name no longer compiles. Where the JSON name is needed
it is `InputKey.name`, read through this coercion. -/
local instance : Coe TaxKernel.InputKey String := ⟨TaxKernel.InputKey.name⟩

/-- the child's investment income as one amount, split by `childLine` into dividends (its own dividends, up to the amount) and interest (the rest): a split target, not an input key; declared here (`registered := false`) -/
def interest_dividendsKey : TaxKernel.InputKey := ⟨"interest+dividends", .amount, "as the 1.x model reads it", .zero, false⟩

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

/-- CIR92 arts31 al2(3),51 al1-3,87,126 and171 chapeau/5(a), income2025/2026.
The caller confirms ordinary gross time-based remuneration subject to 13.07%
ONSS, statutory employee expenses, resident joint assessment and no other
income, deductions or special reductions. Core zero-income facts are checked.
Held official text/URLs/version/hash and year-specific figures:
jobs/ownbeb/X-b4580a9f-sources.json. -/
def terminationOrdinaryReady (g : CanonGlobal) (a : Json) : Bool :=
  let h := hhJ g
  let ads := (TaxKernel.K.«adults».arr h).toList
  (g.year == 2025 || g.year == 2026) &&
  terminationPriorFactsReady a && TaxKernel.K.«terminationOrdinaryNoticeOnlyConfirmed».bool a &&
  !TaxKernel.K.«terminationPaymentNonTimeBasedConfirmed».bool a && TaxKernel.K.«terminationPayment».int a > 0 &&
  ads.length == 2 && TaxKernel.K.«married».bool h && !TaxKernel.K.«marriedThisYear».bool h &&
  !TaxKernel.K.«nonResident».bool h && (h.getObjValAs? Bool "resident").toOption.getD true &&
  ((TaxKernel.K.«children».arr h).toList).isEmpty &&
  ((TaxKernel.K.«incomes».arr g.raw).toList).isEmpty &&
  ads.all (fun p => TaxKernel.K.«age».int p > 0 && TaxKernel.K.«age».int p < 66 &&
    ["wages", "selfEmployment", "pension", "companyCarListPrice"].all (fun k => num p k == 0)) &&
  ((ads.filter fun p => TaxKernel.K.«terminationPayment».int p > 0).length == 1) &&
  ["interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"].all
    (fun k => num h k == 0)

/-- CIR51: «montant brut ... préalablement diminués desdites cotisations»;
«pour les rémunérations des travailleurs: 30 %». AI2026 official21Jan2025:
«Rémunérations des travailleurs ... 5.930»; AI2027 official3Aug2026: «6.070».
CIR171: «sauf si l'impôt ainsi calculé ... est supérieur»; use the lesser State
assessment. Existing art87/130/131/134 functions use the published figures for
each year (including AI2027 ordinary quotient11780, exempt11550). -/
def terminationOrdinaryTaxes (g : CanonGlobal) (a : Json) : Int × Int × Int :=
  let gross := pos (TaxKernel.K.«terminationPayment».int a) * 100
  -- L29June1981art38§2/ONSS2025/3,2026/3 «13,07 %»; code3 has no work bonus.
  let net := gross - divR .halfUp (gross * 1307) 10000
  let taxable := if g.year == 2026 then BETax26.afterForfait net BETax26.p2026
    else BETax.afterForfait net BETax.p2025
  let separate := divR .halfUp
    (taxable * TaxKernel.K.«terminationPriorNormalYearArt171TaxCents».int a)
    (100 * TaxKernel.K.«terminationPriorNormalYearTaxableIncome».int a)
  -- CIR87 «30 % ... sauf si l'impôt Etat ... s'en trouve majoré»;
  -- CIR134§4 exempt-sum allocation; no children or other taxable income.
  let combined := if g.year == 2026 then (BETax26.joint taxable 0 0 0 BETax26.p2026).impotEtat
    else (BETax.joint taxable 0 0 0 BETax.p2025).impotEtat
  (taxable, separate, combined)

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

/-- CIR 92 art. 289ter/1: «réduction des cotisations personnelles de sécurité sociale
réellement accordée sur les rémunérations obtenues pendant la période imposable».
A taxable company-car benefit is added to the wage tax base under art. 36 § 2, but that
synthetic cash wage does not create an actual employee-contribution reduction.
Official historical art. 289ter/1, 15-07-2026 / modified 04-08-2026:
https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/cde38fe4-6bbb-4a56-afb9-5990ef926aa6
SHA256 554a483db1f6e79ba0f7f44ebdbeaedcb6bebcd0e9032a299da5f119a381182a.
The PIT computation in both 2025 and 2026 records the credit and federal tax in cents. -/
def companyCarPitDelta (m : GlobalModel) (args : List String) (g g' : CanonGlobal)
    (name statute : String) (base : Int) : List Charge :=
  let before := (m.computeGlobal args g).pit.getObjValD TaxKernel.K.«detail».name
  let after := (m.computeGlobal args g').pit.getObjValD TaxKernel.K.«detail».name
  let federalBefore := TaxKernel.K.«federalCents».int before
  let federalAfter := TaxKernel.K.«federalCents».int after
  let creditBefore := TaxKernel.K.«fiscalWorkBonusCents».int before
  let creditAfter := TaxKernel.K.«fiscalWorkBonusCents».int after
  let netFederal := divR .halfUp federalAfter 100 - divR .halfUp federalBefore 100
  let actualFederal := divR .halfUp (federalAfter + creditAfter) 100 -
    divR .halfUp (federalBefore + creditBefore) 100
  let lines := delta m args g g' .pit name statute base
  let central := isum ((lines.filter fun c => c.oecd == .pit && c.level == .central).map (·.due))
  let others := lines.filter fun c => !(c.oecd == .pit && c.level == .central)
  let due := central + actualFederal - netFederal
  if due == 0 then others else others ++
    [flatCharge .pit name due (level := .central) (bearer := .entity) (statute := statute) (base := base)]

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

def runAct (m : GlobalModel) (args : List String) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :=
  let g := st.g
  let h := hhJ g
  let ai := if r.who == .adult then i else 0
  match a with
  | .add field hd =>
    let g' := withHh g (if r.who == .child && adultFields.contains field then addTo h 0 field x else addTo h ai field x)
    let charges := if r.key.name == TaxKernel.K.«companyCarListPrice».name && hd == .pit then
        let pit := companyCarPitDelta m args g g' r.name r.statute x
        -- Loi du 29 juin 1981 art. 38 §3quater; ONSS DmfA 2025/1 and
        -- 2026/1: «Cet avantage est soumis à une cotisation patronale de
        -- solidarité». For a petrol car at 90 g/km acquired after 30 June
        -- 2023, the indexed minimum is «37,33 EUR»/month in 2025 and
        -- «42,34 EUR»/month in 2026, or EUR447.96/EUR508.08 for 12 months.
        -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-1/instructions/special_contributions/companycar.html
        -- Held official SHA256 10ebdb452a96b3622d5ac5baa08b6c8d62419c355c1b4bfd073acc5b25e70b5e.
        -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-1/instructions/special_contributions/companycar.html
        -- Held official SHA256 e9b1221ea2e74666ec11da6f15bc7a96ff131202ae3091e4937ac227c239d43d.
        -- Flags certify employer provision, private use for all 12 months,
        -- post-June-2023 acquisition and no transitional pre-July lease option.
        -- Other fuels and periods need their own calculation.
        let petrol := TaxKernel.K.«carFuelType».str person == "petrol" &&
          TaxKernel.K.«carCo2».has person && TaxKernel.K.«carCo2».int person >= 0
        let electric := TaxKernel.K.«carFuelType».str person == "electric" &&
          TaxKernel.K.«carCo2».int person == 0
        let carEligible := (g.year == 2025 || g.year == 2026) &&
          -- Loi du 29 juin 1981 art. 38 §3quater: «Une cotisation de solidarité
          -- est due par l'employeur qui met à la disposition de son travailleur»;
          -- apply the certified vehicle charge to each worker's car.
          (g.household.adults.length == 1 || g.household.adults.length == 2) &&
          (petrol || electric) &&
          TaxKernel.K.«companyCarPrivateUseAllYearConfirmed».bool person &&
          TaxKernel.K.«companyCarPostJune2023NoTransitionalContractConfirmed».bool person
        -- ONSS DmfA 2025/1 and 2026/1: «Pour les véhicules à essence :
        -- [(Y x 9) - 768] : 12 = montant (en EUR)». For 2025, «les montants
        -- doivent être multipliés par 181,93 et divisés par 114,08» and the
        -- post-30 June 2023 coefficient is «2,75 à partir du 1er janvier 2025».
        -- For 2026 the published index is «185,85» / «114,08» and the
        -- coefficient is «4,00 à partir du 1er janvier 2026».
        -- Twelve certified months cancel the formula's monthly divisor 12.
        let petrolAnnual : Int :=
          if g.year == 2025 then
            divR .halfUp ((9 * TaxKernel.K.«carCo2».int person - 768) * 18193 * 275) (11408 * 100)
          else
            divR .halfUp ((9 * TaxKernel.K.«carCo2».int person - 768) * 18585 * 400) (11408 * 100)
        -- ONSS DmfA 2025/1 and 2026/1: the indexed minimum is «37,33 EUR»
        -- per month in 2025 and «42,34 EUR» per month in 2026, rounded to
        -- whole annual euros in this charge representation.
        let annualMinimum : Int := if g.year == 2025 then 448 else 508
        let annualWhole := if petrol && petrolAnnual > annualMinimum then
          petrolAnnual else annualMinimum
        pit ++ (if carEligible then
          [flatCharge .sscEmployer "Cotisation de solidarité pour véhicule de société"
            annualWhole (level := .social) (bearer := .employer)
            (statute := "L29June1981art38§3quater;ONSS2025/1:petrol9Yminus768,index181.93/114.08,multiplier2.75,minimumEUR37.33/month;ONSS2026/1:index185.85/114.08,multiplier4.00,minimumEUR42.34/month;certifiedprivateuse12months,postJune2023acquisition,notransitionalcontract")]
          else [])
      -- ONSS 2025/3 La notion de rémunération: «Constituent de la
      -- rémunération ... les indemnités dues par l'employeur pour rupture
      -- de contrat ... sans préavis soit moyennant un préavis insuffisant».
      -- Ordinary notice indemnity is a separate code-3 occupation; a caller
      -- asserting another legal payment class must use the explicit exception.
      -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/salary/particularcases/end_of_contract.html
      -- Held SHA256 d52469145de6347a191dabaac935ba8a5f7fbe5067a56bf6889f478108db2cd9.
      else if r.key.name == TaxKernel.K.«terminationPayment».name && hd == .ssc &&
          !TaxKernel.K.«terminationPaymentNonTimeBasedConfirmed».bool person then
        -- AR 16.05.2003 art. 2: «Les périodes couvertes par une indemnité de rupture constituent des
        -- occupations distinctes»; «Les jours couverts ... ne sont pas pris en compte dans le calcul de J»;
        -- W excludes «indemnités payées en raison de la rupture ... exprimées en temps de travail».
        -- Official Justel copy updated 07-07-2026: https://www.ejustice.just.fgov.be/eli/arrete/2003/05/16/2003012302/justel
        -- SHA256 0e38294c70466a4d35311064a0365e76d0f0c61f85830ddf70fbe4f9daa1d3e5.
        -- ONSS 2025/3 and 2026/3: «19,88 %» employer base, «4,27 %» wage moderation
        -- on remuneration plus employer base; separate notice-period pay has no structural reduction.
        -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/socialsecuritycontributions/contributions/ordinarycontributions.html
        -- SHA256 7cd0bd7f398d131a4057cace83a6074f2fd7c74768b63607dbd5b10f879dd848;
        -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-3/instructions/socialsecuritycontributions/contributions/ordinarycontributions.html
        -- SHA256 218844e6fbe62c2fe84e1c1ca4288c312d5758af68dc57dd44263824dc5573cd.
        -- ONSS 2025/3 «13,07 %»: a certified Q3-only worker's time-based
        -- notice is assessed as its own occupation under RD 16.05.2003 art. 2.
        -- There are no worked hours in the notice occupation for a work bonus;
        -- keep the ordinary Q3 wage bonus on the original occupation only.
        -- ONSS 2026/3 Bonus à l'emploi excludes «des indemnités payées au
        -- travailleur suite à la rupture irrégulière du contrat de travail
        -- (code rémunération 3 Dmfa) ainsi que des journées qui y sont liées»
        -- from W; the time-based notice remains subject to ordinary 13,07 %.
        -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-3/instructions/deductions/workers_reductions/workbonus.html
        -- Held official copy SHA256 9624096ffebd4395af92302ceec04b28882bc31bfa9157ddc15e212521a7b93b.
        let separateNotice := g.year == 2025 || g.year == 2026
        let employee := if separateNotice then
            [flatCharge .sscEmployee r.name (x * 1307 / 10000)
              (level := .social) (bearer := .withheld)
              (statute := "L29June1981art38§2;RD16May2003art2;ONSS2025/3,2026/3:13.07% ordinary code3 time-based notice occupation,excludedfromworkbonus") (base := x)]
          else (delta m args g g' hd r.name r.statute x).filter (fun c => c.oecd != .sscEmployer)
        let employerDue := x * 1988 / 10000 + x * 11988 * 427 / 100000000
        employee ++ (if employerDue == 0 then [] else
          [flatCharge .sscEmployer r.name employerDue (level := .social) (bearer := .employer)
            (statute := "AR 16.05.2003 art. 2; ONSS 2025/3 and 2026/3 ordinary employer contributions; time-based notice-period pay declared") (base := x)])
      else if r.key.name == TaxKernel.K.«terminationPayment».name && hd == .ssc &&
          TaxKernel.K.«terminationPaymentNonTimeBasedConfirmed».bool person then
        -- The caller rules out the ordinary code-3 period but supplies no
        -- alternative remuneration class, so no social charge is computed.
        []
      else delta m args g g' hd r.name r.statute x
    { st with g := g', out := st.out ++ charges }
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
    let inc := TaxKernel.K.«terminationPriorNormalYearTaxableIncome».int a0
    let taxCents := TaxKernel.K.«terminationPriorNormalYearArt171TaxCents».int a0
    -- CIR92 art. 171, 5°, a): «au taux moyen afférent à l'ensemble des
    -- revenus imposables de la dernière année antérieure pendant laquelle
    -- le contribuable a eu douze mois de revenus professionnels imposables».
    -- The current-year dividends, wages and spouse's PIT do not set this rate.
    if terminationOrdinaryReady g a0 then
      let (taxable, separate, combined) := terminationOrdinaryTaxes g a0
      let etat := min separate combined
      -- Reuse the country's existing Brussels-Capital and City of Brussels
      -- allocations and caller-selected communal rate; this edit changes the
      -- State base under CIR171, not those regional/municipal parameters.
      let red := BETax.reduit etat
      let regional := BETax.regionalTax red
      let detail := (m.computeGlobal args g).pit.getObjValD TaxKernel.K.«detail».name
      let municipal := BETax.pctBp (TaxKernel.K.«communeBp».int detail) (red + regional)
      let citation := r.statute ++ s!"; CIR51/87/126/130-134/171 ordinary notice-only joint assessment; taxableCents={taxable}; separateStateCents={separate}; combinedStateCents={combined}; selectedStateCents={etat}"
      { st with out := st.out ++
          [flatCharge .pit name (divR .halfUp red 100) (statute := citation) (base := x),
           flatCharge .pit "Additionnels régionaux sur indemnité" (divR .halfUp regional 100)
             (statute := citation) (base := x),
           flatCharge .pit "Addition communale sur indemnité" (divR .halfUp municipal 100)
             (level := .local) (statute := citation) (base := x)] }
    else
      -- CIR92 art. 171, 5°, a) applies the average rate to the taxable remuneration (art. 31 al. 2, 3°;
      -- art. 51 al. 1-3: «préalablement diminués desdites cotisations», forfait 30 %), as the joint
      -- ordinary path above does: gross less 13.07 % ONSS (L29June1981 art38 §2), then the art. 51 forfait.
      let netBase : Int :=
        if (g.year == 2025 || g.year == 2026) && !TaxKernel.K.«terminationPaymentNonTimeBasedConfirmed».bool a0 then
          let gross := x * 100
          let net := gross - divR .halfUp (gross * 1307) 10000
          if g.year == 2026 then BETax26.afterForfait net BETax26.p2026 else BETax.afterForfait net BETax.p2025
        else x * 100
      let t := if terminationPriorReady a0 then divR .halfUp (netBase * taxCents) (10000 * inc) else 0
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

def wrap (rs : List Rule) (ds : List DispRule) (m : GlobalModel) : GlobalModel :=
  if rs.isEmpty && ds.isEmpty then m else
    { m with
      families := m.families ++ [family m rs ds],
      unsupported := fun args g =>
        m.unsupported args g ++
        (if g.entity == .company || !((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a =>
            TaxKernel.K.«terminationPayment».int a > 0 && !terminationPriorReady a && !terminationOrdinaryReady g a) then [] else
          ["Termination-payment income tax: CIR92 art171(5)(a) requires the last earlier twelve-month professional-income year's taxable income and article-171 reference tax, plus separate-versus-global assessment; these facts are absent, amount not computed"]) ++
        (if g.entity == .company || !((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a =>
            TaxKernel.K.«terminationPayment».int a > 0 && TaxKernel.K.«terminationPaymentNonTimeBasedConfirmed».bool a) then [] else
          ["Termination-payment social charge: caller confirms a non-time-based payment class; its statutory remuneration code and base are not supplied, amount not computed"]) ++
        (if g.entity == .company || !((TaxKernel.K.«adults».arr (hhJ g)).toList).any (fun a =>
            TaxKernel.K.«employerPensionReserveIncreaseShare».int a > 0 && !pensionReserveReady a) then [] else
          ["Additional employer pension contribution: Loi29June1981 art38§3duodecies requires Sigedis-confirmed pension-objective excess and employer reserve-increase share; current premium alone is not the base, amount not computed"]) }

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

end BeGlobal.HouseholdConcepts

namespace BeGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

/-! ## Belgium (CIR 92 / WIB 92; loi du 29 juin 1981) -/

/-- CIR 92 art. 36 §2, taxable employer-provided vehicle benefit.
SPF Finances public guidance captured 27 Nov 2026:
https://fin.belgium.be/fr/particuliers/declaration-impot/revenus/voitures-de-societe
held official copy SHA256 b5a29941f2bbb2d78176f5c6d0ed3418ba269cc1d233634e5180dcc1a0d85bde.
«1.650 euros par an pour les revenus 2025, exercice d'imposition 2026»;
«1.690 euros par an pour les revenus 2026, exercice d'imposition 2027».
The corresponding reference emissions are petrol/gas 71/70 and diesel 59/58
g/km, respectively. The minimum «s'applique aux voitures de société mises à
disposition»; no provided vehicle means zero benefit. A positive list price
represents a full-year car; day prorating needs separate availability facts. -/
def companyCarBenefit (minimum petrolRef dieselRef : Int) (a : Json) : Int :=
  let p := TaxKernel.K.«companyCarListPrice».int a
  if p ≤ 0 then 0 else
    let ref := if TaxKernel.K.«carFuelType».str a == "diesel" then dieselRef else petrolRef
    let pct := max 400 (min 1800 (550 + 10 * (TaxKernel.K.«carCo2».int a - ref)))
    max minimum (p * 6 / 7 * pct / 10000)

/-- tab movers (1 Dec 2026, revised): the special regime for inbound taxpayers (Loi du 26 janvier 2022, régime spécial
d'imposition des contribuables impatriés, as amended by the Loi du 18 décembre 2025 from 1 January 2025). In the year of
arrival and the four following (`yearsResident` 0-4), after at least five years (60 months) outside Belgium
(`yearsNonResidentBefore`), with a base salary of at least EUR 70,000, the employer pays on top of the base salary a
lump-sum reimbursement of costs proper to the employer of 35 % of it. `wages` is the whole package: base = wages / 1.35,
allowance = the rest. Income tax: the whole allowance is exempt (no ceiling since 2025). Social security: the NSSO keeps
the 2022 limits, 30 % of the base and at most EUR 90,000 a year exempt (Royal Decree of 28 November 1969; Deloitte,
"no adjustment for social security", 2025); the rest of the allowance bears contributions. Returns (allowance exempt
from both, allowance exempt from income tax only). -/
def beInboundParts (a : Json) : Int × Int :=
  let y := TaxKernel.K.«yearsResident».int a (-1)
  let absent := TaxKernel.K.«yearsNonResidentBefore».int a 1000
  let w := TaxKernel.K.«wages».int a
  let base := w * 100 / 135
  let allow := w - base
  if TaxKernel.K.«inboundRegimeElected».bool a && decide (0 ≤ y) && decide (y < 5) && decide (absent ≥ 5) && decide (base ≥ 70000) then
    let ssFree := min allow (min (base * 30 / 100) 90000)
    (ssFree, allow - ssFree)
  else (0, 0)

/-- The part exempt from income tax only enters the 1.x PIT as a cut in wages; that PIT deducts the employee
contribution (13.07 %, no ceiling) from wages itself, so the cut is grossed up by 1 / (1 - 0.1307) to lower the taxable
income by exactly the allowance while the contribution stays on it. -/
def beTaxOnlyCut (a : Json) : Int := ((beInboundParts a).2 * 10000 + 4346) / 8693

/-! model review, 2 Dec 2026. Income stated on a child under the ordinary income keys `dividends`, `interest` or
`unearnedIncome` (before: read by no rule, so the income was untaxed; only `childInvestmentIncome` was read). One rule
set per child: the first of the three keys present leads and takes the child's whole investment income. -/
def kidKeys : List String := ["dividends", "interest", "unearnedIncome"]
def kidLead (c : Json) (k : String) : Bool := (kidKeys.find? (fun q => has c q)) == some k
def kidDiv (c : Json) : Int := max 0 (TaxKernel.K.«dividends».int c)
def kidOrd (c : Json) : Int := max 0 (TaxKernel.K.«interest».int c) + max 0 (TaxKernel.K.«unearnedIncome».int c)
def kidAll (c : Json) : Int := kidDiv c + kidOrd c
def kidRulesFor (k : TaxKernel.InputKey) : List Rule := [
  { key := k, who := .child, name := "Revenus d'un enfant mineur cumulés avec ceux des parents (jouissance légale) (interest)",
    statute := "CIR 92 art. 126 § 4 (les revenus des enfants sont cumulés avec ceux de leurs parents lorsque ces derniers ont la jouissance légale des revenus de leurs enfants); ancien Code civil art. 384 (jusqu'à 18 ans)",
    taxable := fun c _ => if kidLead c k.name && (TaxKernel.K.«age».int c < 18) then kidOrd c else 0, acts := [.add TaxKernel.K.«interest» .pit] },
  { key := k, who := .child, name := "Revenus d'un enfant mineur cumulés avec ceux des parents (jouissance légale) (dividends)",
    statute := "CIR 92 art. 126 § 4 (les revenus des enfants sont cumulés avec ceux de leurs parents lorsque ces derniers ont la jouissance légale des revenus de leurs enfants); ancien Code civil art. 384 (jusqu'à 18 ans)",
    taxable := fun c _ => if kidLead c k.name && (TaxKernel.K.«age».int c < 18) then kidDiv c else 0, acts := [.add TaxKernel.K.«dividends» .pit] },
  { key := k, who := .child, name := "Impôt propre d'un enfant majeur sur ses revenus mobiliers",
    statute := "CIR 92 art. 3, art. 126 § 4 (a contrario)",
    taxable := fun c _ => if kidLead c k.name && (TaxKernel.K.«age».int c ≥ 18) then kidAll c else 0, acts := [.own interest_dividendsKey] } ]
def kidRules : List Rule := kidRulesFor TaxKernel.K.«dividends» ++ kidRulesFor TaxKernel.K.«interest» ++ kidRulesFor TaxKernel.K.«unearnedIncome»

def rules25 : List Rule := kidRules ++ [
  { key := TaxKernel.K.«marriedThisYear», who := .household, name := "Imposition distincte l'année du mariage ou de la cohabitation légale",
    statute := "CIR 92 art. 126 § 2 al. 1er 1° (pour l'année du mariage ou de la déclaration de cohabitation légale, il est établi une imposition distincte au nom de chacun des conjoints; no quotient conjugal, art. 87-88); the children are attached to the first adult",
    taxable := fun h _ => if TaxKernel.K.«married».bool h && TaxKernel.K.«marriedThisYear».bool h then 1 else 0,
    acts := [.separate] },
  { key := TaxKernel.K.«companyCarListPrice», who := .adult, name := "Avantage de toute nature: voiture de société",
    statute := "CIR92art36§2;SPF Finances Voitures de société income2025/AI2026: catalogue6/7,CO2refpetrol71g/diesel59g,minEUR1650/year when car provided all year; partial year requires days; official public page captured27Nov2026 SHA256 b5a29941f2bbb2d78176f5c6d0ed3418ba269cc1d233634e5180dcc1a0d85bde",
    taxable := fun a _ => companyCarBenefit 1650 71 59 a,
    acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«terminationPayment», who := .adult, name := "Indemnité de rupture (imposition distincte au taux moyen)",
    statute := "CIR92art31al2(3),art171(5)(a):last earlier year with twelve months taxable professional income;L7April2019arts2-3 effectiveAI2019;prior-year rate and separate/global comparison certified by inputs;L29June1981arts23,38 social contributions",
    taxable := fun a _ => TaxKernel.K.«terminationPayment».int a, acts := [.average "Impôt sur l'indemnité de rupture", .add TaxKernel.K.«wages» .ssc] },
  { key := TaxKernel.K.«employerPensionContribution», who := .adult, name := "Cotisation spéciale sur les versements patronaux de pension complémentaire",
    statute := "CIR 92 art. 38 § 1 al. 1 18° (non imposables); loi du 29 juin 1981 art. 38 § 3ter (cotisation spéciale de 8,86 %)",
    taxable := fun a _ => TaxKernel.K.«employerPensionContribution».int a, acts := [.levy .sscEmployer .employer .social "Cotisation spéciale 8,86 %" 886] },
  -- Loi du 29 juin 1981 art. 38 §3duodecies; ONSS DmfA 2025/1:
  -- «En cas de dépassement de cet objectif de pension, l'employeur est
  -- redevable d'une cotisation de 3 % sur sa part dans l'augmentation des
  -- réserves acquises». Official https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-1/instructions/special_contributions/other_specialcontributions/high-extra-legal-pensions.html
  -- held SHA256 b4fa60805e59d6668310cd1947c9eeef39a1184b55a33483be4126c8f93e3507.
  { key := TaxKernel.K.«employerPensionReserveIncreaseShare», who := .adult,
    name := "Cotisation additionnelle sur réserves de pension complémentaire",
    statute := "L29June1981art38§3duodecies;ONSS DmfA2025/1:3% of Sigedis-confirmed employer share of acquired-reserve increase when pension objective exceeded;separate from art38§3ter premium levy",
    taxable := fun a _ => if pensionReserveReady a then TaxKernel.K.«employerPensionReserveIncreaseShare».int a else 0,
    acts := [.levy .sscEmployer .employer .social "Cotisation additionnelle sur réserves de pension complémentaire" 300] },
  { key := TaxKernel.K.«inboundRegimeElected», who := .adult, name := "Régime spécial des contribuables impatriés: allocation hors impôt et hors cotisations",
    statute := "Loi du 26 janvier 2022 (régime spécial d'imposition des contribuables impatriés), as amended by the Loi du 18 décembre 2025 (M.B. 30 décembre 2025) from 1 January 2025: costs proper to the employer reimbursed on top of the base salary, 35 % of it, exempt from income tax without ceiling; base salary at least EUR 70,000; five years (three more on request); not resident nor within 150 km of the border in the previous 60 months; circulaire 2026/C/51. Social security (NSSO, unchanged since 2022): exempt up to 30 % of the base and EUR 90,000 a year",
    taxable := fun a _ => - (beInboundParts a).1, acts := [.add TaxKernel.K.«wages» .income] },
  { key := TaxKernel.K.«inboundRegimeElected», who := .adult, name := "Régime spécial des contribuables impatriés: allocation hors impôt seulement",
    statute := "Loi du 26 janvier 2022 as amended by the Loi du 18 décembre 2025: the part of the 35 % allowance above the NSSO's 30 % / EUR 90,000 limit is exempt from income tax but bears social security contributions",
    taxable := fun a _ => - beTaxOnlyCut a, acts := [.add TaxKernel.K.«wages» .pit] },
  { key := TaxKernel.K.«childEarnings», who := .child, name := "Impôt et cotisations de l'enfant sur sa rémunération",
    statute := "CIR 92 art. 3 (habitants du Royaume), art. 31 (rémunérations des travailleurs)",
    taxable := fun c _ => TaxKernel.K.«childEarnings».int c, acts := [.own TaxKernel.K.«wages»] } ]

def rules26 : List Rule :=
  rules25.map fun r =>
    if r.key.name == TaxKernel.K.«companyCarListPrice».name then
      { r with
        statute := "CIR92art36§2;SPF Finances Voitures de société income2026/AI2027: «1.690 euros par an» for a car provided all year, CO2refpetrol70g/diesel58g; official public page captured27Nov2026 SHA256 b5a29941f2bbb2d78176f5c6d0ed3418ba269cc1d233634e5180dcc1a0d85bde"
        taxable := fun a _ => companyCarBenefit 1690 70 58 a }
    else if r.key.name == TaxKernel.K.«employerPensionReserveIncreaseShare».name then
      -- ONSS DmfA 2026/3: «À partir de l'année de cotisation 2026,
      -- le taux de 3% s'élève à 12,50%». Official held
      -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-3/instructions/special_contributions/other_specialcontributions/high-extra-legal-pensions.html
      -- SHA256 b0a26af6efe43c08c3e08af8c3c9b9e35a03fd8b54a2e44cf249213307f281ee.
      { r with
        statute := "L29June1981art38§3duodecies;ONSS DmfA2026/3:12.50% of Sigedis-confirmed employer share of acquired-reserve increase when pension objective exceeded;separate from art38§3ter premium levy"
        acts := [.levy .sscEmployer .employer .social "Cotisation additionnelle sur réserves de pension complémentaire" 1250] }
    else r
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end BeGlobal.HouseholdConcepts

namespace BeGlobal.HouseholdConcepts
open TaxKernel TaxKernel.Global Lean

def dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d
def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m
def outer (d : DatedModel) : DatedModel := outerDated rules25 rules26 disp25 disp26 d

end BeGlobal.HouseholdConcepts


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : BeGlobal.HouseholdConcepts.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : BeGlobal.HouseholdConcepts.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : BeGlobal.HouseholdConcepts.bp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: hand calculation for marginal bands (lower bound, bp): 10 % of the first 10,000 + 20 % of the next 15,000 = 1,000 + 3,000)
example : BeGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 25000 = 4000 := by decide
-- provenance: property (independent expected value: an amount inside the first band pays only that band's rate, 10 % of 8,000)
example : BeGlobal.HouseholdConcepts.bandTax [(0, 1000), (10000, 2000)] 8000 = 800 := by decide
-- provenance: property (independent expected value: a zero-rate first band up to 10,000, then 20 % of 5,000 = 1,000)
example : BeGlobal.HouseholdConcepts.bandTax [(0, 0), (10000, 2000)] 15000 = 1000 := by decide
-- provenance: property (independent expected value: schema, an `against` field is `name` (enters the base in full, 100 % = 10000 bp) or `name*bp`)
#guard BeGlobal.HouseholdConcepts.fieldRate "wages" == ("wages", 10000)
#guard BeGlobal.HouseholdConcepts.fieldRate "pension*5000" == ("pension", 5000)
-- provenance: property (independent expected value: hand calculation from the documented rule: a field `name*bp` brings bp of itself into the base, and a deduction takes from each field at most what it brings; self-employment 10,000 at 5,000 bp brings 5,000, so deducting 3,000 removes 6,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (BeGlobal.HouseholdConcepts.arr (BeGlobal.HouseholdConcepts.hhJ (BeGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 3000)) "adults").map (fun a => (BeGlobal.HouseholdConcepts.num a "selfEmployment", BeGlobal.HouseholdConcepts.num a "wages")) == [(4000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, deducting 8,000: self-employment brings at most 5,000 (all 10,000 removed), the other 3,000 comes off the wages in full)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (BeGlobal.HouseholdConcepts.arr (BeGlobal.HouseholdConcepts.hhJ (BeGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*5000", "wages"] 8000)) "adults").map (fun a => (BeGlobal.HouseholdConcepts.num a "selfEmployment", BeGlobal.HouseholdConcepts.num a "wages")) == [(0, 17000)]
    | .error _ => false)
  | .error _ => false)
-- provenance: property (independent expected value: hand calculation, at 1,000 bp (10 %) self-employment 10,000 brings 1,000; deducting 500 removes 5,000 of it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"wages\":20000,\"selfEmployment\":10000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (BeGlobal.HouseholdConcepts.arr (BeGlobal.HouseholdConcepts.hhJ (BeGlobal.HouseholdConcepts.deductOn g 0 ["selfEmployment*1000"] 500)) "adults").map (fun a => (BeGlobal.HouseholdConcepts.num a "selfEmployment", BeGlobal.HouseholdConcepts.num a "wages")) == [(5000, 20000)]
    | .error _ => false)
  | .error _ => false)
-- B1 helper tests: end
