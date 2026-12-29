import CnhkGlobal.Y2026.PitLine

/-!
# Hong Kong SAR: profits tax of a sole proprietor and personal assessment (IRO, Cap. 112, Parts 4 and 7)

* **s. 14 (2) (b), Sch. 8A s. 2**: 7.5 % on assessable profits "up to $2,000,000", 15 % on the part over it.
* **s. 16AA, Sch. 3B**: the mandatory contributions a self-employed person pays under Cap. 485 are deducted from the profits,
  at most $18,000 "as reduced by the amount of any sum which is allowable to that person as a deduction under ... section
  26G". Contributions are estimated as for wages: 5 % of the income from $85,200 to $360,000 a year (Cap. 485 Sch. 2 item 3,
  Sch. 3 item 3), aged 18 to 64.
* **s. 100 (2), (4), Sch. 43**: 2025/26, 100 % of the tax, at most $3,000, for profits tax and once for the tax under personal
  assessment; no entry for 2026/27.
* **s. 41**: an individual of 18 or over may elect (1); spouses not living apart who both have assessable income may elect
  jointly (1A); no separate election beside a joint salaries tax assessment (1B).
* **s. 42**: total income is the net assessable value of the property, the net assessable income and the assessable profits,
  less the Part 4A deductions and the year's loss (2).
* **ss. 42A, 43**: one assessment, less the Part 5 allowances, at the Sch. 2 rates, at most the standard rate on the total
  income as reduced; the property, salaries and profits taxes already charged are set off (43 (2)) and any excess is repaid
  (43 (3)).
* **s. 29**: spouses who elect jointly have the married person's allowance (1A); one who elects alone has it only when the
  spouse has no salaries income and has not elected as well (1) (b) (i).

The election is taken when it lowers the household's tax, like the joint assessment of s. 10 (2) in `Salaries.lean`; a
declared one (`personalAssessmentElectedSeparately`) is taken whatever it costs. The result is one charge, the tax under Part
7 less the taxes set off, negative when tax is repaid. Rent is the couple's in equal shares (s. 42 (1) proviso (a)). Not
modelled for want of an input: interest on money borrowed to produce the rent (s. 42 (1) proviso), losses brought forward,
rents given as separate income records.
-/

namespace CnhkGlobal.PersonalAssessment
open TaxKernel TaxKernel.Global Lean CnhkGlobal.Salaries

def yearParams (year : Nat) : Params := if year ≥ 2026 then CnhkGlobal.Y2026.p26 else p25

/-- s. 5 (1A) (b) (ii): the rent less 20 % for repairs and outgoings. -/
def netAssessableValue (rent : Int) : Int := divR .down (8000 * pos rent) BP
/-- s. 5 (1), Sch. 1 (b): 15 %. -/
def propertyTax (nav : Int) : Int := divR .down (1500 * nav) BP

/-- Sch. 8A s. 2. -/
def sch8A : Schedule := Schedule.ofList [(0, 750), (2000000, 1500)]
-- provenance: property (well-formedness of the parameter record)
theorem sch8A_valid : TaxKernel.Schedule.wf sch8A = true := by decide

/-- s. 16AA (1), (2) (b), for adult `i`: the ceiling is what the contributions on wages (s. 26G) leave of it. -/
def selfEmployedMpf (p : Params) (c : HouseholdLine) (i : Nat) : Int :=
  let a : Adult := (c.adults[i]?).getD {}
  let employee := min (pos (employeeRetirementDeductionBase p c i a)) p.mpfMax
  min (mpfMandatory a.age a.selfEmployment) (p.mpfMax - employee)

/-- s. 100 (2), (4), Sch. 43. -/
def reduction (p : Params) (tax : Int) : Int := min (tax * p.cutBp / BP) p.cutMax

def profitsTaxGross (profits : Int) : Int := sch8A.tax Rule.unitDown (pos profits)
def profitsTax (p : Params) (profits : Int) : Int := profitsTaxGross profits - reduction p (profitsTaxGross profits)

/-- The profits tax of a sole proprietor on profits `x` with contributions `mpf`. -/
def profitsCharge (p : Params) (x mpf : Int) (event : String) : Charge :=
  charge .pit "Profits tax (unincorporated business)" x (fun y => pos (y - mpf)) profitsTaxGross
    (credit := reduction p (profitsTaxGross (pos (x - mpf)))) (event := event)
    (statute := "IRO s. 14 (2) (b), Sch. 8A s. 2: 7.5 % on the first HKD 2,000,000, 15 % above; s. 16AA, Sch. 3B: mandatory MPF contributions as a self-employed person, estimated"
      ++ (if p.cutMax > 0 then s!"; s. 100 (2), Sch. 43 ({p.ya}: 100 %, at most ${p.cutMax})" else ""))

/-- What Part 7 reads of one individual. `profits` are after s. 16AA; negative: the year's loss (s. 42 (2) (b)). -/
structure Person where
  salaries : Int := 0
  nav : Int := 0
  profits : Int := 0
  /-- s. 26G and s. 26S amounts within their ceilings, s. 26E, s. 26D -/
  deductions : Int := 0
  /-- s. 26C: limited to 35 % of the total income (s. 26C (2) (b) (iii)) -/
  gifts : Int := 0

/-- s. 42 (1). -/
def Person.totalIncome (x : Person) : Int := pos x.salaries + pos x.nav + pos x.profits
/-- s. 42 (2). -/
def Person.taken (p : Params) (x : Person) : Int :=
  pos x.deductions + min (pos x.gifts) (x.totalIncome * p.donationBp / BP) + pos (-x.profits)

/-- ss. 42A (1), 43 (1), (1A), 100 (4): `assess` is the same computation as for salaries tax (Sch. 2 on the income less
allowances, at most the standard rate before them, less the reduction). One spouse's excess of deductions over income is
set off against the other's income (s. 42 (5)). -/
def tax (p : Params) (xs : List Person) (allowances : Int) : Assessed :=
  assess p "personal assessment" (isum (xs.map (·.totalIncome))) (isum (xs.map (·.taken p))) allowances

/-- One spouse, or an adult who is not married: the taxes of Parts 2, 3 and 4 when no election is made, and the allowances. -/
structure Side where
  x : Person
  age : Nat
  /-- property and profits tax charged -/
  other : Int
  /-- Part 4A deductions from salaries -/
  salariesDed : Int
  /-- the election is a declared fact -/
  declared : Bool := false

def Side.due (p : Params) (s : Side) (elects : Bool) (allowances : Int) : Int :=
  if elects then (tax p [s.x] allowances).due
  else (if s.x.salaries > 0 then (assess p "" s.x.salaries s.salariesDed allowances).due else 0) + s.other

def Side.may (s : Side) : Bool := s.age ≥ 18 && s.x.totalIncome > 0
def Side.elections (s : Side) : List Bool := if !s.may then [false] else if s.declared then [true] else [false, true]

/-- The adults of a line as Part 7 reads them. -/
def sides (p : Params) (c : HouseholdLine) : List Side :=
  let n := c.adults.length
  let nav := netAssessableValue c.rentalIncome
  let ptax := propertyTax nav
  let two := n ≥ 2
  let a (i : Nat) : Adult := (c.adults[i]?).getD {}
  let inc (i : Nat) : Int := assessableIncome p c i (a i)
  let nav2 := if two then half2 nav else 0
  let prof (i : Nat) : Int := (a i).selfEmployment - (if (a i).selfEmployment > 0 then selfEmployedMpf p c i else 0)
  -- pension contributions and gifts go to the adults `Salaries.compute` gives them to, or by total income without salaries
  let has (i : Nat) : Bool := if inc 0 > 0 || (two && inc 1 > 0) then inc i > 0 else nav > 0 || prof i > 0
  let gifts := if pos c.charitable ≥ p.donationMin then pos c.charitable else 0
  let sh (x : Int) : Int × Int := if two then share x (has 0) (has 1) else (x, 0)
  let (t1, t2) := sh (pos c.pensionContributions)
  let (g1, g2) := sh gifts
  let (h1, h2) := homeLoan c
  let mk (i : Nat) (nav ptax tvc gift extra : Int) : Side :=
    let own := min (pos (employeeRetirementDeductionBase p c i (a i))) p.mpfMax + min (pos tvc) p.tvcMax + extra
    { x := { salaries := inc i, nav := nav, profits := prof i, deductions := own, gifts := gift }, age := (a i).age,
      other := ptax + (if (a i).selfEmployment > 0 then profitsTax p (prof i) else 0),
      salariesDed := own + min (pos gift) (pos (inc i) * p.donationBp / BP),
      declared := jflag (adultRaw c i) "personalAssessmentElectedSeparately" == some true }
  if n == 0 then [] else
  if !two then [mk 0 nav ptax t1 g1 (h1 + elderlyCareDeduction p c)] else
  let ptax2 := propertyTax nav2
  [mk 0 (nav - nav2) (ptax - ptax2) t1 g1 h1, mk 1 nav2 ptax2 t2 g2 h2]

/-- The household's taxes of Parts 2, 3, 4 and 7 under every choice with at least one election: `(tax, elections)`. -/
def choices (p : Params) (c : HouseholdLine) : List (Int × String) :=
  let kids := childAllowance p c + disabledChildAllowance p c
  match sides p c with
  | [s] => if s.may then [(s.due p true (soleAllowances p c), "adult 1")] else []
  | [s, u] =>
    let own (i : Nat) (u : Side) (uElects toMe : Bool) : Int :=
      let spouse := 1 - i
      -- s. 29 (1) (b) (i): the spouse has no salaries income and has not elected separately
      (if c.married && u.x.salaries ≤ 0 && !uElects then p.married + disabledSpouseAllowance p c spouse else p.basic)
        + personalDisabilityAllowance p c i + (if toMe then kids + singleParentAllowance p c i else 0)
    let each := s.elections.flatMap fun e => u.elections.flatMap fun f =>
      if !e && !f then [] else [true, false].map fun first =>
        (s.due p e (own 0 u f first) + u.due p f (own 1 s e (!first)),
          if e && f then "adults 1 and 2 separately" else if e then "adult 1" else "adult 2")
    let apart := c.adults.zipIdx.any fun (_, i) => jflag (adultRaw c i) "livedApartFromSpouseThroughoutYear" == some true
    let joint := if c.married && !apart && !s.declared && !u.declared && (s.age ≥ 18 || u.age ≥ 18)
        && s.x.totalIncome > 0 && u.x.totalIncome > 0 then
      [((tax p [s.x, u.x] (p.married + kids + personalDisabilityAllowance p c 0 + personalDisabilityAllowance p c 1)).due,
        "adults 1 and 2 jointly")] else []
    each ++ joint
  | _ => []

/-- The taxes of Parts 2, 3 and 4 as charged. -/
def charged (p : Params) (c : HouseholdLine) : Int := (compute p c).total + isum ((sides p c).map (·.other))

/-- The best choice, when it is below the taxes charged or when an election is declared. -/
def election (p : Params) (c : HouseholdLine) : Option (Int × String) :=
  if c.adults.length > 2 then none else
  match choices p c with
  | [] => none
  | x :: xs =>
    let best := xs.foldl (fun b y => if y.1 < b.1 then y else b) x
    if best.1 < charged p c || (sides p c).any (fun s => s.declared && s.may) then some best else none

def charges (p : Params) (c : HouseholdLine) : List Charge :=
  match election p c with
  | none => []
  | some (t, who) =>
    let d := t - charged p c
    if d == 0 then [] else
    [flatCharge .pit "Personal assessment (tax under Part 7 less the taxes set off)" d (event := who)
      (statute := "IRO ss. 29 (1), (1A), 41 (1)-(1B), 42, 42A, 43 (1), (1A), (2), (3), Sch. 2, Sch. 1 (a)"
        ++ (if p.cutMax > 0 then s!"; s. 100 (4), Sch. 43 ({p.ya}: 100 %, at most ${p.cutMax})" else ""))]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Without a declared election, personal assessment never raises the household's tax. -/
theorem charges_nonpos (p : Params) (c : HouseholdLine) (h : (sides p c).any (fun s => s.declared && s.may) = false) :
    ∀ x ∈ (election p c), x.1 < charged p c := by
  intro x hx
  unfold election at hx
  split at hx
  · simp at hx
  · split at hx
    · simp at hx
    · simp only [h, Bool.or_false, decide_eq_true_eq] at hx
      split at hx
      · rename_i hlt
        simp only [Option.mem_def, Option.some.injEq] at hx
        subst hx; exact hlt
      · simp at hx

/-! ## Guards -/

-- IRD "2026-27 Budget - Tax Measures", Example 5: Mr Chan 335,000 salaries, 120,000 rent, annuity premiums 60,000, parents'
-- allowances 75,000 (2025/26) or 82,500 (2026/27); Mrs Chan 180,000
def chan : Person := { salaries := 335000, nav := netAssessableValue 120000, deductions := 60000 }
def mrsChan : Person := { salaries := 180000 }
-- provenance: official-example (IRD example2627.pdf, Example 5)
#guard netAssessableValue 120000 == 96000 && propertyTax 96000 == 14400
#guard (tax p25 [chan, mrsChan] (264000 + 75000)).gross == 18040
#guard (tax p25 [chan] (132000 + 75000)).gross == 10960
#guard (tax p25 [mrsChan] 132000).gross == 960
-- the same after the measures: s. 100 (4) once per assessment; Sch. 4 of 2026/27
#guard (tax p25 [chan, mrsChan] (264000 + 75000)).due == 15040
#guard (tax p25 [chan] (132000 + 75000)).due == 7960
#guard (tax CnhkGlobal.Y2026.p26 [chan, mrsChan] (290000 + 82500)).due == 12990
-- Mr Chan alone 8,350, with Mrs Chan's salaries tax of 700: 9,050
#guard (tax CnhkGlobal.Y2026.p26 [chan] (145000 + 82500)).due == 8350 && (assess CnhkGlobal.Y2026.p26 "" 180000 0 145000).due == 700

def sole (age : Nat) (w se rent : Int) : HouseholdLine :=
  { id := "a", adults := [{ age := age, wages := w, selfEmployment := se }], rentalIncome := rent }
def se1 (p : Params) (age : Nat) (w se : Int) : Int × Int :=
  let m := selfEmployedMpf p (sole age w se 0) 0
  (m, (profitsCharge p se m "adult 1").due)
-- provenance: statute (IRO ss. 14 (2) (b), 16AA, 100 (2), Sch. 3B, 8A, 43; Cap. 485 Sch. 2, 3)
-- no contribution below 85,200; 4,260 there; 18,000 from 360,000 on; none at 65 or 17
#guard [85199, 85200, 359999, 360000, 500000].map (fun x => (se1 p25 40 0 x).1) == [0, 4260, 17999, 18000, 18000]
#guard [17, 18, 64, 65].map (fun a => (se1 p25 a 0 360000).1) == [0, 18000, 18000, 0]
-- wages of 200,000 use 10,000 of the ceiling, wages of 360,000 all of it
#guard [(200000, 360000), (360000, 360000), (85199, 360000)].map (fun (w, s) => (se1 p25 40 w s).1) == [8000, 0, 18000]
-- 7.5 % less 3,000: nothing up to 40,000 (tax 3,000), one dollar at 40,014; no reduction for 2026/27
#guard [40000, 40013, 40014].map (fun x => (se1 p25 40 0 x).2) == [0, 0, 1]
#guard (se1 CnhkGlobal.Y2026.p26 40 0 40000).2 == 3000
-- 2,018,000 less 18,000: 150,000; above it 15 %
#guard [2018000, 2018100].map (fun x => (se1 p25 40 0 x).2) == [147000, 147015]
#guard [2018000, 2018100].map (fun x => (se1 CnhkGlobal.Y2026.p26 40 0 x).2) == [150000, 150015]

def booked (p : Params) (c : HouseholdLine) : Int := charged p c + isum ((charges p c).map (·.due))
-- provenance: statute (IRO ss. 41-43; hand arithmetic, 2026/27: basic allowance 145,000, married 290,000)
-- a landlord of 70 with rent 100,000: 80,000 is below the allowance; property tax 12,000 is repaid
#guard (charged CnhkGlobal.Y2026.p26 (sole 70 0 0 100000), booked CnhkGlobal.Y2026.p26 (sole 70 0 0 100000)) == (12000, 0)
-- rent 250,000: 200,000 - 145,000 = 55,000: 1,000 + 300 = 1,300 against 30,000
#guard (charged CnhkGlobal.Y2026.p26 (sole 70 0 0 250000), booked CnhkGlobal.Y2026.p26 (sole 70 0 0 250000)) == (30000, 1300)
-- profits of 6,000,000 aged 70: 750,000 of profits tax against 15 % / 16 % of the whole: no election
#guard (election CnhkGlobal.Y2026.p26 (sole 70 0 6000000 0)).isNone
-- salaries 400,000 and a loss of 100,000, aged 70: 155,000 (15,700) instead of 255,000 (25,350)
#guard (charged CnhkGlobal.Y2026.p26 (sole 70 400000 (-100000) 0), booked CnhkGlobal.Y2026.p26 (sole 70 400000 (-100000) 0)) == (25350, 9700)
-- salaries only: nothing to elect for
#guard [0, 100000, 145000, 400000, 6000000].all fun w => (charges CnhkGlobal.Y2026.p26 (sole 70 w 0 0)).isEmpty
-- under 18: no election (s. 41 (1) (a))
#guard (election CnhkGlobal.Y2026.p26 (sole 17 0 0 100000)).isNone && (election CnhkGlobal.Y2026.p26 (sole 18 0 0 100000)).isSome

def pair (married : Bool) (w1 s1 w2 s2 rent : Int) (declared : Bool := false) : HouseholdLine :=
  { id := "a", married := married, rentalIncome := rent,
    adults := [{ age := 70, wages := w1, selfEmployment := s1 }, { age := 70, wages := w2, selfEmployment := s2 }],
    raw := Json.mkObj [("adults", Json.arr #[Json.mkObj [("personalAssessmentElectedSeparately", Json.bool declared)], Json.mkObj []])] }
-- provenance: statute (IRO ss. 29, 41-43; hand arithmetic, 2026/27)
-- one earner of 600,000, the other with half of rent 100,000 only. The earner keeps the married allowance while the spouse does not
-- elect: 600,000 + 40,000 - 290,000 = 350,000 is 41,500, plus the spouse's property tax 6,000; both elect: 640,000 - 145,000
-- = 495,000 is 66,150; jointly 680,000 - 290,000 = 390,000 is 48,300; no election: 310,000 is 34,700 plus 12,000 = 46,700
#guard charged CnhkGlobal.Y2026.p26 (pair true 600000 0 0 0 100000) == 46700
#guard (election CnhkGlobal.Y2026.p26 (pair true 600000 0 0 0 100000)).isNone
-- one spouse without salaries earns 250,000 of profits: 18,750; alone 105,000 is 4,500, and the first loses the married allowance;
-- jointly 850,000 - 290,000 = 560,000 is 77,200; no election 34,700 + 18,750 = 53,450
#guard (charged CnhkGlobal.Y2026.p26 (pair true 600000 0 0 250000 0), booked CnhkGlobal.Y2026.p26 (pair true 600000 0 0 250000 0)) == (53450, 53450)
-- both with little: 100,000 of salaries and 250,000 of profits: jointly 350,000 - 290,000 = 60,000 is 1,600; the second alone 4,500
#guard (charged CnhkGlobal.Y2026.p26 (pair true 100000 0 0 250000 0), election CnhkGlobal.Y2026.p26 (pair true 100000 0 0 250000 0)) == (18750, some (1600, "adults 1 and 2 jointly"))
-- not married: only separately
#guard election CnhkGlobal.Y2026.p26 (pair false 100000 0 0 250000 0) == some (4500, "adult 2")
-- a declared separate election is taken although it costs more
#guard (charges CnhkGlobal.Y2026.p26 (pair true 600000 0 0 0 100000 true)).map (·.due) == [47500 - 46700]

end CnhkGlobal.PersonalAssessment
