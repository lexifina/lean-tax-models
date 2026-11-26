import TaxKernel.Global

/-!
# Hong Kong SAR: salaries tax (Inland Revenue Ordinance, Cap. 112, Parts 3, 4A and 5)

One year of assessment per `Params`; the PIT line of the key labelled 2025 is the year of assessment 2025/26
(1.4.2025-31.3.2026), `p25` below; key 2026 (2026/27) is `CnhkGlobal.Y2026.p26`. Read in the HKLII consolidations of
Cap. 112 (versions of 25.7.2025, id 51521, and 22.5.2026, id 55836, the latest on 23.11.2026) and Cap. 485 (versions
of 23.5.2025 and 5.10.2026). 2025 fix (FINDINGS CN-HK 2025-FIX-W2).

* **s. 8 (1)**: salaries tax on income from an office or employment and from any pension; here the adults' `wages`
  and `pension` (all taken as arising in Hong Kong, s. 8 (1A)).
* **s. 12B, s. 13**: tax at the Sch. 2 rates on the net chargeable income (net assessable income less Part 4A
  deductions and Part 5 allowances), but not more than the standard rate on the net income before allowances
  (s. 13 (2)); **Sch. 2** "for the year of assessment 2018/19 and for each year after that year": 2 / 6 / 10 / 14 %
  on four bands of $50,000, 17 % on the remainder; **Sch. 1 (a)** "for the year of assessment 2024/25 and for each
  year after that year": 15 % on the first $5,000,000, 16 % on the remainder.
* **Part 4A**: s. 26G (mandatory MPF contributions as an employee, at most $18,000, Sch. 3B item 5), s. 26S
  (voluntary MPF contributions, at most $60,000 with annuity premiums, Sch. 3F) for the household's
  `pensionContributions`, s. 26C (approved charitable donations, at least $100 in all, at most 35 % of the
  assessable income, s. 26C (2A)) for `charitable`. The household's two amounts are split equally between the
  adults with assessable income.
* **MPF Schemes Ordinance (Cap. 485)** s. 7A (4), (5), (7), Sch. 2 and 3, s. 2 "relevant employee" (18 to below
  65): 5 % of the wages from $7,100 a month ($85,200 a year) up to $30,000 a month ($360,000 a year).
* **Part 5, Sch. 4**: basic (s. 28), married person's (s. 29: the spouse has no assessable income, or the couple
  elects joint assessment), child (s. 31 (1): under 18; 18 to 24 in full-time education, line field `"student"`;
  18 or over and disabled, `"disabled"`), the additional child allowance in the year of birth (s. 31 (1A): age 0)
  and from 2026/27 in the next year (s. 31 (1B): age 1), at most nine children each (s. 31 (5)); single parent
  (s. 32: not married, one allowance). Ages are read as at the end of the year of assessment (IRD 2026-27 Budget
  page: "all children under the age of two by the end of the year of assessment").
* **s. 10 (2), (3)**: spouses are assessed separately unless they elect joint assessment; the election is taken
  where the law allows it (one spouse's deductions and allowances exceed the income, or both have net chargeable
  income) and it lowers the tax. All child allowances go to one spouse (s. 31 (3)): the one that lowers the tax.
* **s. 100 (1), Sch. 43**: 2025/26, 100 % of the tax, at most $3,000 per assessment (a jointly assessed couple
  has one, IRD 2026-27 Budget page).
Whole dollars, cents dropped. Not modelled (no household input): the other deductions and allowances listed in
`notModelled`; profits tax of an unincorporated business and personal assessment (listed per line).
-/

namespace CnhkGlobal.Salaries
open TaxKernel TaxKernel.Global Lean

/-- The figures of one year of assessment. -/
structure Params where
  ya : String
  /-- Sch. 2: rates on the net chargeable income -/
  bands : Schedule
  /-- Sch. 1 (a): standard rates on the net income (s. 13 (2)) -/
  standard : Schedule
  /-- Sch. 4: s. 28, s. 29, s. 31 (1), (1A), (1B), s. 32 -/
  basic : Int
  married : Int
  child : Int
  childBirth : Int
  childNext : Int
  childMax : Nat := 9
  singleParent : Int
  /-- Sch. 3B item 5, Sch. 3F -/
  mpfMax : Int := 18000
  tvcMax : Int := 60000
  /-- s. 26C (1), (2A) -/
  donationBp : Int := 3500
  donationMin : Int := 100
  /-- s. 100 (1), Sch. 43: percentage (bp) and cap; 0 = no reduction for the year -/
  cutBp : Int := 0
  cutMax : Int := 0
  statute : String

/-- Sch. 2, "For the year of assessment 2018/19 and for each year after that year". -/
def sch2 : Schedule := Schedule.ofList [(0, 200), (50000, 600), (100000, 1000), (150000, 1400), (200000, 1700)]
/-- Sch. 1 (a), "For the year of assessment 2024/25 and for each year after that year" (10 of 2024 s. 19). -/
def sch1 : Schedule := Schedule.ofList [(0, 1500), (5000000, 1600)]

/-- The year of assessment 2025/26 (key 2025): Sch. 4 "For the years of assessment 2023/24 to 2025/26 inclusive";
Sch. 43 "For the year of assessment 2025/26" (added by Ord. 2 of 2026 s. 6). -/
def p25 : Params :=
  { ya := "2025/26", bands := sch2, standard := sch1,
    basic := 132000, married := 264000, child := 130000, childBirth := 130000, childNext := 0, singleParent := 132000,
    cutBp := 10000, cutMax := 3000,
    statute := "IRO (Cap. 112) ss. 8, 10, 12B, 13, Sch. 2 (2018/19 on), Sch. 1 (a) (2024/25 on: 15 % to $5,000,000, 16 %); ss. 26C, 26G, 26S, Sch. 3B, 3F; ss. 28, 29, 31, 32, Sch. 4 (2023/24 to 2025/26); s. 100 (1), Sch. 43 (2025/26: 100 %, at most $3,000; Ord. 2 of 2026); MPF Schemes Ordinance (Cap. 485) s. 7A, Sch. 2, 3" }

/-- One assessment (a person, or a jointly assessed couple). -/
structure Assessed where
  who : String
  income : Int
  deductions : Int
  netIncome : Int
  allowances : Int
  nci : Int
  progressive : Int
  standard : Int
  gross : Int
  cut : Int
  due : Int

/-- s. 12B, s. 13 (1), (2), s. 100 (1): deductions (at most the income), allowances, the lower of the progressive and the
standard-rate tax, less the year's reduction. -/
def assess (p : Params) (who : String) (income ded allow : Int) : Assessed :=
  let inc := pos income
  let d := min (pos ded) inc
  let ni := inc - d
  let nci := pos (ni - pos allow)
  let prog := p.bands.tax {} nci
  let std := p.standard.tax {} ni
  let g := min prog std
  let cut := min (g * p.cutBp / BP) p.cutMax
  { who, income := inc, deductions := d, netIncome := ni, allowances := pos allow, nci, progressive := prog,
    standard := std, gross := g, cut, due := g - cut }

/-- Cap. 485 Sch. 2 item 1 (a) and Sch. 3 item 1 (a), as a year: $7,100 and $30,000 a month. -/
def mpfMinYear : Int := 85200
def mpfMaxYear : Int := 360000

/-- Cap. 485 s. 7A (4), (5), (7) and s. 2 ("relevant employee": 18 or over and below 65): the employee's mandatory
contribution, 5 % of the relevant income up to the maximum level, none below the minimum level. -/
def mpfMandatory (age : Nat) (wages : Int) : Int :=
  if age < 18 || age ≥ 65 then 0
  else if pos wages < mpfMinYear then 0
  else min (pos wages) mpfMaxYear * 500 / BP

/-! ## Reading the line (never a panicking accessor) -/

def jget (j : Json) (k : String) : Json := match j.getObjVal? k with | .ok v => v | .error _ => Json.null
def jflag (j : Json) (k : String) : Option Bool := match jget j k with | .bool b => some b | _ => none
def jnum (j : Json) : Int := match j with | .num n => numToInt n | _ => 0
def jstr (j : Json) : String := match j with | .str s => s | _ => ""

/-- The line's own record of child `i` (for `"student"` and `"disabled"`). -/
def childRaw (c : Canon) (i : Nat) : Json :=
  match jget c.raw "children" with
  | .arr a => (a[i]?).getD Json.null
  | _ => Json.null

/-- s. 31 (1) (a)-(c). -/
def childEligible (c : Canon) (i : Nat) (age : Nat) : Bool :=
  age < 18 || (age < 25 && jflag (childRaw c i) "student" == some true) || jflag (childRaw c i) "disabled" == some true

/-- A child of 18 or over whose education or disability the line does not give. -/
def childUnknown (c : Canon) (i : Nat) (age : Nat) : Bool :=
  age ≥ 18 && !childEligible c i age && (jflag (childRaw c i) "disabled").isNone
    && (age ≥ 25 || (jflag (childRaw c i) "student").isNone)

def eligibleAges (c : Canon) : List Nat :=
  (c.children.zipIdx.filter fun (ch, i) => childEligible c i ch.age).map (·.1.age)

/-- s. 31 (1), (1A), (1B), (5): nine children at most in each item. -/
def childAllowance (p : Params) (c : Canon) : Int :=
  let a := eligibleAges c
  let n (k : Nat) : Int := Int.ofNat (min k p.childMax)
  n a.length * p.child + n (a.filter (· == 0)).length * p.childBirth + n (a.filter (· == 1)).length * p.childNext

/-- s. 8 (1) (a), (b): assessable income of an adult. -/
def income (a : Adult) : Int := pos a.wages + pos a.pension

/-- A household amount split between the adults with assessable income. -/
def share (x : Int) (e1 e2 : Bool) : Int × Int :=
  if e1 && e2 then (half1 x, half2 x) else if e1 then (x, 0) else if e2 then (0, x) else (0, 0)

/-- Part 4A deductions of one person (s. 26G / Sch. 3B, s. 26S / Sch. 3F, s. 26C (2) (a) (ii) (A)). -/
def ownDed (p : Params) (inc mpf tvc gift : Int) : Int :=
  min (pos mpf) p.mpfMax + min (pos tvc) p.tvcMax + min (pos gift) (pos inc * p.donationBp / BP)

def total (xs : List Assessed) : Int := isum (xs.map (·.due))

structure Result where
  mode : String
  childTo : String
  items : List Assessed

/-- The household's salaries tax for the year of `p`. -/
def compute (p : Params) (c : Canon) : Result :=
  let a1 : Adult := c.adults.headD {}
  let kids := childAllowance p c
  let hasKids := !(eligibleAges c).isEmpty
  let gifts := if pos c.charitable ≥ p.donationMin then pos c.charitable else 0
  let pc := pos c.pensionContributions
  let i1 := income a1
  let m1 := mpfMandatory a1.age a1.wages
  match (c.adults.drop 1).head? with
  | none =>
    let spa := if hasKids && !c.married then p.singleParent else 0
    let d1 := ownDed p i1 m1 pc gifts
    { mode := "single", childTo := "adult 1",
      items := [assess p "adult 1" i1 d1 (p.basic + kids + spa)].filter (·.income > 0) }
  | some a2 =>
    let i2 := income a2
    let m2 := mpfMandatory a2.age a2.wages
    let (t1, t2) := share pc (i1 > 0) (i2 > 0)
    let (g1, g2) := share gifts (i1 > 0) (i2 > 0)
    let d1 := ownDed p i1 m1 t1 g1
    let d2 := ownDed p i2 m2 t2 g2
    if c.married then
      if i1 > 0 && i2 > 0 then
        let s1 := [assess p "adult 1" i1 d1 (p.basic + kids), assess p "adult 2" i2 d2 p.basic]
        let s2 := [assess p "adult 1" i1 d1 p.basic, assess p "adult 2" i2 d2 (p.basic + kids)]
        let sep := if total s2 < total s1 then (s2, "adult 2") else (s1, "adult 1")
        let jd := min (pos m1) p.mpfMax + min (pos m2) p.mpfMax + min t1 p.tvcMax + min t2 p.tvcMax
          + min (g1 + g2) ((i1 + i2) * p.donationBp / BP)
        let j := assess p "adults 1 and 2 (joint assessment)" (i1 + i2) jd (p.married + kids)
        let condA := sep.1.any fun a => a.deductions + a.allowances > a.income
        let condB := sep.1.all fun a => a.nci > 0
        if (condA || condB) && j.due < total sep.1 then { mode := "joint", childTo := "adults 1 and 2", items := [j] }
        else { mode := "separate", childTo := sep.2, items := sep.1 }
      else if i1 > 0 then { mode := "separate", childTo := "adult 1", items := [assess p "adult 1" i1 d1 (p.married + kids)] }
      else if i2 > 0 then { mode := "separate", childTo := "adult 2", items := [assess p "adult 2" i2 d2 (p.married + kids)] }
      else { mode := "separate", childTo := "", items := [] }
    else
      let spa := if hasKids then p.singleParent else 0
      let s1 := [assess p "adult 1" i1 d1 (p.basic + kids + spa), assess p "adult 2" i2 d2 p.basic]
      let s2 := [assess p "adult 1" i1 d1 p.basic, assess p "adult 2" i2 d2 (p.basic + kids + spa)]
      let sep := if total s2 < total s1 then (s2, "adult 2") else (s1, "adult 1")
      { mode := "separate", childTo := sep.2, items := sep.1.filter (·.income > 0) }

def Result.total (r : Result) : Int := Salaries.total r.items

/-- What the line does not compute for want of a household input (the same on every line). -/
def notModelled : List String :=
  ["deductions with no household input: outgoings and expenses (s. 12 (1) (a)), self-education (s. 12 (1) (e)), home loan interest (s. 26E), domestic rents (s. 26Y), elderly residential care (s. 26D), VHIS premiums (s. 26K), annuity premiums (s. 26O), assisted reproductive services (s. 26ZG)",
   "allowances with no household input: dependent parent and grandparent (ss. 30, 30A), dependent brother or sister (s. 30B), disabled dependant (s. 31A), personal disability (s. 28A)",
   "income from employment taken as wholly arising in Hong Kong (s. 8 (1A)); MPF mandatory contributions from wages / 12 a month"]

def assessedJson (a : Assessed) : Json :=
  Json.mkObj [("who", Json.str a.who), ("assessableIncome", toJson a.income), ("deductions", toJson a.deductions),
    ("netIncome", toJson a.netIncome), ("allowances", toJson a.allowances), ("netChargeableIncome", toJson a.nci),
    ("progressive", toJson a.progressive), ("standardRate", toJson a.standard),
    ("basis", Json.str (if a.standard < a.progressive then "standard" else "progressive")),
    ("taxBeforeReduction", toJson a.gross), ("reduction", toJson a.cut), ("tax", toJson a.due)]

/-- The PIT line of the year of `p` (the 1.x output fields, so `jsonIncomeTax` reads it; MPF is not a tax). -/
def line (p : Params) (_ : List String) (c : Canon) : Json :=
  let r := compute p c
  let mpf := (c.adults.map fun a => toJson (mpfMandatory a.age a.wages)).toArray
  Json.mkObj [("id", Json.str c.id), ("country", Json.str "CN-HK"), ("currency", Json.str "HKD"),
    ("incomeTax", toJson r.total), ("surtaxes", Json.mkObj []), ("localIncomeTax", toJson (0 : Int)),
    ("employeeSocial", toJson (0 : Int)), ("benefits", toJson (0 : Int)),
    ("detail", Json.mkObj [("tax", Json.str "Salaries tax"), ("yearOfAssessment", Json.str p.ya),
      ("assessment", Json.str r.mode), ("childAllowancesClaimedBy", Json.str r.childTo),
      ("mpfMandatoryContributions", Json.arr mpf), ("assessments", Json.arr (r.items.map assessedJson).toArray),
      ("statute", Json.str p.statute),
      ("note", Json.str "MPF contributions (Cap. 485) are paid to private trustees, not a tax: deducted under s. 26G, not charged; interest, dividends and capital gains of individuals are not chargeable to salaries tax")]),
    ("unsupported", Json.arr (notModelled.map Json.str).toArray)]

/-- The PIT line's charges (`GlobalModel.pitCharges`): one per assessment; a line with no assessable income books one
charge of 0; a line that is not a salaries-tax line books nothing. -/
def chargeOf (st : String) (a : Json) : Charge :=
  { oecd := .pit, tax := "Salaries tax", event := jstr (jget a "who"),
    base := jnum (jget a "assessableIncome"),
    relieved := if jstr (jget a "basis") == "standard" then jnum (jget a "netIncome") else jnum (jget a "netChargeableIncome"),
    gross := jnum (jget a "taxBeforeReduction"), credit := jnum (jget a "reduction"),
    due := jnum (jget a "taxBeforeReduction") - jnum (jget a "reduction"), statute := st }

def zeroCharge (st : String) : Charge :=
  { oecd := .pit, tax := "Salaries tax", event := "year", base := 0, relieved := 0, gross := 0, due := 0, statute := st }

def chargesOf (d : Json) : List Charge :=
  let st := jstr (jget d "statute")
  match jget d "assessments" with
  | .arr a => if a.isEmpty then [zeroCharge st] else a.toList.map (chargeOf st)
  | _ => [zeroCharge st]

def charges (j : Json) : List Charge :=
  match jget j "detail" with
  | .obj kvs => chargesOf (Json.obj kvs)
  | _ => []

theorem chargesOf_wf (d : Json) : ∀ c ∈ chargesOf d, c.WF := by
  intro c hc
  unfold chargesOf at hc
  split at hc
  · split at hc
    · simp only [List.mem_singleton] at hc; subst hc; simp [Charge.WF, zeroCharge]
    · simp only [List.mem_map] at hc
      obtain ⟨a, _, rfl⟩ := hc
      simp [Charge.WF, chargeOf]
  · simp only [List.mem_singleton] at hc; subst hc; simp [Charge.WF, zeroCharge]

/-- Every salaries-tax charge satisfies the master equation (`due = gross - credit`). -/
theorem charges_wf (j : Json) : ∀ c ∈ charges j, c.WF := by
  intro c hc
  unfold charges at hc
  split at hc
  · exact chargesOf_wf _ c hc
  · simp at hc

/-- Inputs this year's salaries tax does not compute, listed on the line (a missing fact is never charged as 0). -/
def notes (p : Params) (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  let c := g.household
  let pre := s!"CN-HK salaries tax {p.ya}: "
  (c.adults.zipIdx.filterMap fun (a, i) => if a.selfEmployment > 0 then
      some (pre ++ s!"adult {i + 1} selfEmployment: profits tax on an unincorporated business (IRO s. 14, Sch. 8A) and personal assessment (Part 7) not computed") else none)
  ++ (if c.rentalIncome > 0 then [pre ++ "household rentalIncome: property tax (IRO s. 5) and personal assessment not computed (property tax is charged on income items of kind rent)"] else [])
  ++ (c.children.zipIdx.filterMap fun (ch, i) => if childUnknown c i ch.age then
      some (pre ++ s!"child {i + 1} (age {ch.age}): full-time education or disability not given (IRO s. 31 (1) (b), (c)): child allowance not granted") else none)
  ++ (if c.married && c.adults.length < 2 then [pre ++ "married with one adult: the spouse's income is not given (IRO s. 29 (1) (b)): married person's allowance not granted"] else [])
  ++ (g.incomes.zipIdx.filterMap fun (i, k) => if [IncomeKind.wages, IncomeKind.pension, IncomeKind.selfEmployment].contains i.kind then
      some (pre ++ s!"income {k + 1} ({i.kind.name}): salaries tax, profits tax and personal assessment are computed on the household's adults only: not computed") else none)

/-! ## Guards: IRD "2026-27 Budget - Tax Measures", Examples (www.ird.gov.hk/eng/pdf/2026/example2627.pdf), the
2025/26 columns; GovHK "Tax Rates of Salaries Tax & Personal Assessment" (standard rate zone, 2024/25 & 2025/26). -/

-- Example 1: income 380,000, basic 132,000: NCI 248,000, tax 24,160, less the 2025/26 reduction 3,000: 21,160
#guard (assess p25 "x" 380000 0 132000).nci == 248000
#guard (assess p25 "x" 380000 0 132000).gross == 24160
#guard (assess p25 "x" 380000 0 132000).due == 21160
-- Example 2: 500,000 less TVC 60,000; basic + single parent + child 394,000: NCI 46,000, tax 920, reduced to 0
#guard (assess p25 "x" 500000 60000 394000).nci == 46000
#guard (assess p25 "x" 500000 60000 394000).gross == 920
#guard (assess p25 "x" 500000 60000 394000).due == 0
-- Example 3 (joint): 920,000 less VHIS + domestic rents 128,000; MPA + child + additional child + 2 x 75,000 = 674,000
#guard (assess p25 "x" 920000 128000 674000).nci == 118000
#guard (assess p25 "x" 920000 128000 674000).gross == 5800
#guard (assess p25 "x" 920000 128000 674000).due == 2800
-- Example 4 (standard rate): 5,300,000 less 200,000; MPA 264,000: progressive 804,120, two-tiered standard 766,000
#guard (assess p25 "x" 5300000 200000 264000).progressive == 804120
#guard (assess p25 "x" 5300000 200000 264000).standard == 766000
#guard (assess p25 "x" 5300000 200000 264000).due == 763000
-- Example 5 (separate assessment before personal assessment): Mr Chan 2,080, Mrs Chan 960
#guard (assess p25 "x" 335000 60000 207000).gross == 2080
#guard (assess p25 "x" 180000 0 132000).gross == 960
-- standard rate zone 2025/26: single 2,022,000 and married + 2 children 5,708,000: both taxes equal there
#guard (assess p25 "x" 2022000 0 132000).progressive == 303300
#guard (assess p25 "x" 2022000 0 132000).standard == 303300
#guard (assess p25 "x" 5708000 0 524000).progressive == 863280
#guard (assess p25 "x" 5708000 0 524000).standard == 863280
#guard (assess p25 "x" 2122000 0 132000).gross == 318300
#guard (assess p25 "x" 2122000 0 132000).progressive == 320300
-- MPF (Cap. 485): none below $7,100 a month, 5 %, at most $1,500 a month; none from 65 or under 18
#guard mpfMandatory 40 85199 == 0
#guard mpfMandatory 40 85200 == 4260
#guard mpfMandatory 40 400000 == 18000
#guard mpfMandatory 65 400000 == 0
#guard mpfMandatory 17 400000 == 0

-- households (an employee of 65 or over pays no MPF, as in the IRD examples)
def hEx1 : Canon := { id := "a", adults := [{ age := 66, wages := 380000 }] }
def hEx1m : Canon := { id := "a", adults := [{ age := 40, wages := 380000 }] }
def hEx2 : Canon := { id := "a", adults := [{ age := 66, wages := 500000 }], children := [{ age := 3 }], pensionContributions := 60000 }
def hJoint : Canon := { id := "a", married := true, adults := [{ age := 66, wages := 800000 }, { age := 66, wages := 50000 }] }
def hSep : Canon := { id := "a", married := true, adults := [{ age := 66, wages := 400000 }, { age := 66, wages := 400000 }] }
def hOne : Canon := { id := "a", married := true, adults := [{ age := 66, wages := 600000 }, { age := 66 }] }
def hBirth : Canon := { id := "a", married := true, adults := [{ age := 66, wages := 1000000 }, { age := 66 }], children := [{ age := 0 }] }
def hNext : Canon := { id := "a", married := true, adults := [{ age := 66, wages := 1000000 }, { age := 66 }], children := [{ age := 1 }] }
def h19 : Canon := { id := "a", adults := [{ age := 66, wages := 500000 }], children := [{ age := 19 }] }
def h19s : Canon := { h19 with raw := Json.mkObj [("children", Json.arr #[Json.mkObj [("age", toJson (19 : Nat)), ("student", Json.bool true)]])] }
def hNone : Canon := { id := "a", adults := [{ age := 40, wages := 100000 }] }

#guard (compute p25 hEx1).total == 21160
-- MPF 18,000 deducted: NCI 230,000, 21,100 less 3,000
#guard (compute p25 hEx1m).total == 18100
#guard (compute p25 hEx2).total == 0
#guard ((compute p25 hEx2).items.map (·.gross)) == [920]
-- joint (Mrs' allowance exceeds her income, s. 10 (2) (a)): 850,000 - 264,000 = 586,000: 81,620 - 3,000
#guard (compute p25 hJoint).mode == "joint"
#guard (compute p25 hJoint).total == 78620
-- separate: 2 x (27,560 - 3,000)
#guard (compute p25 hSep).mode == "separate"
#guard (compute p25 hSep).total == 49120
-- one spouse with income: married person's allowance (s. 29 (1) (b) (i)): NCI 336,000: 39,120 - 3,000
#guard (compute p25 hOne).total == 36120
-- year of birth (s. 31 (1A)): 264,000 + 2 x 130,000: NCI 476,000: 62,920 - 3,000; the next year nothing more in 2025/26
#guard (compute p25 hBirth).total == 59920
#guard (compute p25 hNext).total == 82020
-- a child of 19: no allowance unless in full-time education (s. 31 (1) (b))
#guard (compute p25 h19).total == 41560
#guard (compute p25 h19s).total == 1600
#guard (compute p25 hNone).total == 0
-- the line and its charges
#guard (charges (line p25 [] hEx1)).map (·.due) == [21160]
#guard (charges (line p25 [] hEx1)).map (·.credit) == [3000]
#guard (charges (line p25 [] hJoint)).map (·.event) == ["adults 1 and 2 (joint assessment)"]
#guard (charges (line p25 [] hNone)).map (·.due) == [0]
#guard (charges (line p25 [] hNone)).length == 1
#guard (charges Json.null).isEmpty
#guard jsonIncomeTax (line p25 [] hSep) == 49120

end CnhkGlobal.Salaries
