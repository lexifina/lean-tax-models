import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Saint Lucia: income tax of a resident individual and the employee's NIC contribution, income years 2025–2026

Sources: Revised Laws of Saint Lucia (2023), "Showing the law as at 31 December 2023", Attorney General's Chambers
(attorneygeneralchambers.com/laws-of-saint-lucia; the publisher Global law names; files in `lc/law/`):
* Income Tax Act Cap. 15.02:
  - s. 13: "Any income accrued to a married woman ... shall be charged to tax in her own name".
  - s. 44(4)(a) (Act 21 of 2022, substituted by Act 19 of 2023): "effective from the 1st day of January, 2023 the
    aggregate allowances and deductions permitted under Parts 6 and 7, excluding the personal allowance and deduction
    for medical expenses shall not exceed $30,000".
  - s. 45 and Schedule 6: personal allowance "2023 | $ 25,000 effective 1 January, 2023" (Act 21 of 2022).
  - s. 46: spouse allowance "$1,500 in respect of his or her spouse", "reduced where the spouse has assessable income in
    excess of $1,500 by $1 for each dollar of the excess".
  - s. 48(1)–(4): resident individual who maintained a child born during the income year, or under 16 at the
    commencement of the income year, or irrespective of age a student child or invalid child, is entitled to a deduction
    of $1,000, unless the child's income from any source exceeds $1,000 (s. 48(2)); apportioned if 2 or more
    individuals contribute (s. 48(3)). Modelled for tax year 2026 onwards.
  - s. 49(1)–(4): resident individual who maintained a student child (within s. 48(4)) aged at least 10 during the
    income year is entitled to a deduction of $2,000 in lieu of s. 48 (s. 49(4)); apportioned if 2 or more individuals
    contribute (s. 49(3)). Modelled for tax year 2026 onwards.
  - s. 50(1)–(5): resident individual who maintained a relative who was a university student during the income year is
    entitled to a deduction of $5,000 in lieu of s. 48 (s. 50(3)); apportioned if 2 or more individuals contribute
    (s. 50(4)). Modelled for tax year 2026 onwards.
  - s. 53(1)(b), (2): deduction of "contributions under the National Insurance Corporation Act" (with life premiums)
    not exceeding "the lower of (a) one-tenth of his or her assessable income; or (b) eight thousand dollars".
  - s. 80(1) and Schedule 5 para. 1 (Act 21 of 2022): "2023 | On the first $15,000 and under | 15% | On the next $15,000
    viz. 15,001 - 30,000 | 20% | On the remainder | 30%" (the latest row: it applies to 2025 and 2026).
* National Insurance Corporation Act Cap. 16.01: s. 28(2), Schedule 2: "the employer's and employee's contribution
  shall each be 5% of the total salary or wages"; s. 29, Schedule 3 para. 1: employees "whose remuneration is in excess
  of $60,000 per annum ... are exempted in respect of that portion in excess of $60,000 or such other limit" fixed under
  s. 30(d). Under s. 26(1), a registered person in insurable employment "shall remain so insured until he or she
  satisfies the conditions for retirement". S.I. 102/2002 s. 2 fixes the pensionable age "From 1st January 2015 and
  thereafter 65 years" (2025 and 2026). Ordinary wages at ages 60–64 represent continuing insured employment;
  first registration outside the entry age, special coverage under s. 27, and retirement status are not inputs.
  Section 37(a) preserves an employer's liability for an employee receiving a benefit who is under pensionable age.
-/

namespace LcTax
open TaxKernel

/-- Schedule 5 para. 1 (income year 2023 row). -/
def sched : Schedule := Schedule.ofList [(0, 1500), (15000, 2000), (30000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def nicEligibleAge (age : Nat) : Bool := age ≥ 16 && age < 65

def nicAnnual (age : Nat) (wage : Int) : Int :=
  if nicEligibleAge age then divR .down (500 * min (pos wage) 60000) 10000 else 0

structure Person where
  nic : Int
  chargeable : Int
  tax : Int

/-- Schedule 6 (s. 45): personal allowance "2023 | $ 25,000 effective 1 January, 2023" (Act 21 of 2022). -/
def personalAllowance : Int := 25000

/-- IRD convention (`--ird-code`, rule 8: the authority's published method): IRD Saint Lucia's PAYE calculator
(irdstlucia.gov.lc/payecalculator, saved as law/d7/ird_paye_calculator_page.html, sha256 23b3acad...) computes
"const allowance = digits * 100" from the PAYE tax code, whose default is "254M", with the note "the allowance code itself
changed alongside the rate change (184M -> 254M)": the IRD's codes carry 400 above the Schedule 6 allowance in both
periods (18,000 -> 184; 25,000 -> 254). No provision for the extra 400 was found in the Act (Revised Edition 2023, ss.
44-59, Schedule 6). Round D7. -/
def irdCodeAllowance : Int := 25400

/-- Income Tax Act Cap. 15.02 s. 44(4)(a) as substituted by the Income Tax (Amendment) Act No. 2 of 2026, s. 4:
"effective from the 1st day of January, 2025 the aggregate allowances and deductions permitted under Parts 6 and 7,
excluding the personal allowance and deduction for medical expenses must not exceed forty thousand dollars"
(was thirty thousand under Act 19 of 2023). Used on the 2026 path only. -/
def parts67Cap : Int := 40000

/-- s. 48(1) as substituted by Act No. 2 of 2026, s. 5: "is entitled to a deduction of five thousand dollars". -/
def s48Deduction : Int := 5000
/-- s. 48(2) as substituted by Act No. 2 of 2026, s. 5: no deduction for "any child whose income from any source
during the income year exceeds five thousand dollars". -/
def s48ChildIncomeLimit : Int := 5000
/-- s. 49(2) as substituted by Act No. 2 of 2026, s. 6: "five thousand dollars in respect of any one child". -/
def s49Deduction : Int := 5000
/-- s. 50(2) as substituted by Act No. 2 of 2026, s. 7: "ten thousand dollars in respect of any one person". -/
def s50Deduction : Int := 10000

def seniorWageExemption (year : Nat) (facts : Lean.Json) (adult : Adult) : Int :=
  let citizen := match facts.getObjVal? TaxKernel.K.«national».name with
    | .ok (.bool national) => national
    | _ => match facts.getObjVal? TaxKernel.K.«nationality».name with
      | .ok (.str nationality) => nationality.toUpper == "LC"
      | _ => false
  if (year == 2025 || year == 2026) && citizen && TaxKernel.K.«resident».bool facts && adult.age ≥ 60 then
    min (pos adult.wages) 6000
  else 0

/-- Residency check for ss. 48-50 deductions: defaults to resident (consistent with ss. 45-46 in this model)
unless explicitly marked non-resident on the adult or household JSON. -/
def isResidentAdult (raw : Lean.Json) (adultFact : Lean.Json) : Bool :=
  match adultFact.getObjVal? TaxKernel.K.«resident».name with
  | .ok (.bool b) => b
  | _ =>
    if TaxKernel.K.«nonResident».bool adultFact || TaxKernel.K.«nonResident».bool raw then false
    else match raw.getObjVal? TaxKernel.K.«resident».name with
      | .ok (.bool b) => b
      | _ => true

/-- Child's income from any source during the income year for the s. 48(2) $1,000 disqualification test. -/
def childIncome (cj : Lean.Json) : Int :=
  let total := pos (TaxKernel.K.«income».int cj)
  let parts :=
    pos (TaxKernel.K.«childEarnings».int cj) +
    pos (TaxKernel.K.«childInvestmentIncome».int cj) +
    pos (TaxKernel.K.«wages».int cj) +
    pos (TaxKernel.K.«interest».int cj) +
    pos (TaxKernel.K.«dividends».int cj) +
    pos (TaxKernel.K.«selfEmployment».int cj)
  max total parts

/-- Per-child deduction under Income Tax Act Cap. 15.02 (Revised Laws 2023, amounts as amended by Act No. 2 of 2026
from 1 January 2025):
- s. 50(1)-(3): $10,000 for a university student (in lieu of s. 48);
- s. 49(1)-(4): $5,000 for a student child aged >= 10 (in lieu of s. 48; no child-income cap);
- s. 48(1)-(2): $5,000 for a child born in the year / under 16 / student / invalid whose income <= $5,000. -/
def childDeductionOne (child : Child) (cj : Lean.Json) : Int :=
  let isUniversity :=
    TaxKernel.K.«universityStudent».bool cj || TaxKernel.K.«inHigherEducation».bool cj || TaxKernel.K.«university».bool cj
  let isStudent :=
    TaxKernel.K.«student».bool cj || TaxKernel.K.«studentChild».bool cj || TaxKernel.K.«inEducation».bool cj
  let isInvalid := TaxKernel.K.«invalid».bool cj || TaxKernel.K.«disabled».bool cj
  if isUniversity then s50Deduction
  else if child.age ≥ 10 && isStudent then s49Deduction
  else if (child.age < 16 || isStudent || isInvalid) && childIncome cj ≤ s48ChildIncomeLimit then s48Deduction
  else 0

def assessableIncome (adult : Adult) (exemptWages : Int) : Int :=
  pos adult.wages + pos adult.selfEmployment + pos adult.pension - exemptWages

/-- Non-child Parts 6-7 deductions (s. 46 spouse allowance + s. 53 NIC deduction). -/
def personBaseOtherDed (a : Adult) (spouseInc : Option Int) (exemptWages : Int := 0) : Int :=
  let w := pos a.wages
  let nic := nicAnnual a.age w
  let assessable := assessableIncome a exemptWages
  let s53 := min nic (min 8000 (assessable / 10))
  let spouse := match spouseInc with
    | some si => pos (1500 - pos (si - 1500))
    | none => 0
  spouse + s53

def person (allowance : Int) (a : Adult) (spouseInc : Option Int) (exemptWages : Int := 0)
    (childDed : Int := 0) (applyCap : Bool := false) : Person :=
  let w := pos a.wages
  let nic := nicAnnual a.age w
  let assessable := assessableIncome a exemptWages
  let baseOther := personBaseOtherDed a spouseInc exemptWages
  let other := if applyCap then min parts67Cap (baseOther + pos childDed) else baseOther + pos childDed
  let chargeable := pos (assessable - allowance - other)
  { nic := nic, chargeable := chargeable, tax := sched.tax Rule.unitDown chargeable }

/-- Compare two adults for allocating household child deductions (higher pre-child chargeable income first,
tie-broken by usable Parts 6-7 headroom then assessable income; symmetric under spouse swap). -/
def betterChildClaimant (a b : Int × Int × Int) : Bool :=
  a.1 > b.1 || (a.1 == b.1 && (a.2.1 > b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≥ b.2.2)))

def out (args : List String) (c : HouseholdLine) : Out :=
  let allow := if args.contains "--ird-code" then irdCodeAllowance else personalAllowance
  let applyChild2026 := c.year ≥ 2026
  let facts := (TaxKernel.K.«adults».arr c.raw).toList
  let adults := c.adults.zipIdx.map fun (adult, index) =>
    let af := facts.getD index Lean.Json.null
    (adult, seniorWageExemption c.year af adult, isResidentAdult c.raw af)
  let income (entry : Adult × Int × Bool) := assessableIncome entry.1 entry.2.1
  let entriesWithSpouse : List (Adult × Int × Bool × Option Int) :=
    match adults with
    | [first, second] =>
      if c.married then
        -- s. 46: one spouse claims; the model gives it to the higher earner (the allowance is the same either way)
        if income first ≥ income second then
          [(first.1, first.2.1, first.2.2, some (income second)), (second.1, second.2.1, second.2.2, none)]
        else
          [(first.1, first.2.1, first.2.2, none), (second.1, second.2.1, second.2.2, some (income first))]
      else
        [(first.1, first.2.1, first.2.2, none), (second.1, second.2.1, second.2.2, none)]
    | entries => entries.map (fun e => (e.1, e.2.1, e.2.2, none))
  let childFacts := (TaxKernel.K.«children».arr c.raw).toList
  let rawChildDed : Int :=
    if applyChild2026 then
      sumInts (c.children.zipIdx.map fun (ch, idx) => childDeductionOne ch (childFacts.getD idx Lean.Json.null))
    else 0
  let adultScore (e : Adult × Int × Bool × Option Int) : Int × Int × Int :=
    let pre := person allow e.1 e.2.2.2 e.2.1 0 applyChild2026
    let baseOther := personBaseOtherDed e.1 e.2.2.2 e.2.1
    let usable := if e.2.2.1 then min (pos (parts67Cap - baseOther)) pre.chargeable else 0
    (pre.chargeable, usable, assessableIncome e.1 e.2.1)
  -- Allocate ss. 48-50 child deductions to resident claimant(s); for 2 resident adults, apportion any excess
  -- above the primary earner's usable chargeable/cap headroom to the second resident adult (ss. 48(3), 49(3), 50(4)).
  let childDeds : List Int :=
    if !applyChild2026 || rawChildDed ≤ 0 then
      entriesWithSpouse.map (fun _ => 0)
    else
      match entriesWithSpouse with
      | [] => []
      | [e0] => [if e0.2.2.1 then rawChildDed else 0]
      | [e0, e1] =>
        let r0 := e0.2.2.1
        let r1 := e1.2.2.1
        if !r0 && !r1 then [0, 0]
        else if r0 && !r1 then [rawChildDed, 0]
        else if !r0 && r1 then [0, rawChildDed]
        else
          let s0 := adultScore e0
          let s1 := adultScore e1
          if betterChildClaimant s0 s1 then
            let d0 := min rawChildDed s0.2.1
            [d0, rawChildDed - d0]
          else
            let d1 := min rawChildDed s1.2.1
            [rawChildDed - d1, d1]
      | es =>
        let scored := es.zipIdx.map fun (e, i) => (i, e.2.2.1, adultScore e)
        let bestIdx : Option Nat :=
          scored.foldl (fun acc (i, isRes, sc) =>
            if !isRes then acc
            else match acc with
              | none => some (i, sc)
              | some (bi, bsc) => if betterChildClaimant sc bsc then some (i, sc) else some (bi, bsc)
          ) (none : Option (Nat × (Int × Int × Int))) |>.map (·.1)
        es.zipIdx.map fun (_, i) => if bestIdx == some i then rawChildDed else 0
  let ps : List Person :=
    (entriesWithSpouse.zip childDeds).map fun (e, cd) =>
      person allow e.1 e.2.2.2 e.2.1 cd applyChild2026
  let allocatedChildDed := sumInts childDeds
  let exemptWages := sumInts (adults.map (·.2.1))
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then
      ["interest, dividends, rents and gains not modelled"] else []) ++
    (if !applyChild2026 && c.children.length > 0 then
      ["child maintenance/education deductions (ss. 48-50) need inputs: not modelled"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employed NIC not modelled"] else []) ++
    (if c.adults.any (fun adult => adult.wages > 0 && adult.age ≥ 60 && adult.age < 65) then
      ["NIC ages 60–64: ordinary continuing insured employment (Act s. 26; S.I. 102/2002 s. 2); first registration and retirement status not distinguished"] else [])
  Out.make c "LC" "XCD" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.nic)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.chargeable))), Out.d "nic" (sumInts (ps.map (·.nic))),
      Out.dStr "note" "individual taxation (s. 13); allowance 25,000 (Sch. 6), spouse 1,500 tapered (s. 46); NIC 5 % to 60,000 deductible up to min(10 %, 8,000) (s. 53); 15/20/30 % (Sch. 5, 2023 row)"] ++
      (if exemptWages > 0 then
        [Out.d "seniorWagesExempt" exemptWages,
         Out.dStr "seniorWagesStatute" "Income Tax Act, Cap. 15.02 s. 25(1)(k)(iii), S.I. 225/2025 s. 2(a): wages of a resident Saint Lucia citizen aged at least 60, up to XCD 6,000 per person"]
       else []) ++
      (if applyChild2026 && allocatedChildDed > 0 then
        [Out.d "childDeduction" allocatedChildDed,
         Out.dStr "childDeductionStatute" "Income Tax Act, Cap. 15.02 (Revised Laws 2023), ss. 44(4)(a), 48-50: child maintenance ($1,000), student child >=10 ($2,000), university student ($5,000), subject to $30,000 Parts 6-7 aggregate cap"]
       else []))
    (unsupported := unsup ++ ["law as at 31 December 2023 (Revised Edition); later Acts not reached", "mortgage interest and home deductions (s. 54) need inputs"])

def country : Country :=
  { code := "LC", name := "Saint Lucia (Income Tax Act Cap. 15.02, Revised Edition 2023)", currency := "XCD", year := "2025", compute := out [], computeWith := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 15000 = 2250
#guard sched.tax Rule.unitDown 30000 = 5250
#guard nicAnnual 40 100000 = 3000
#guard nicAnnual 60 60000 = 3000
#guard nicAnnual 65 60000 = 0
/- The IRD code's extra 400 costs 60 / 80 / 120 of tax in the 15 / 20 / 30 % bands. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person personalAllowance { age := 40, wages := 60000 } none).tax - (person irdCodeAllowance { age := 40, wages := 60000 } none).tax = 120
/- Child deductions (ss. 48-50, 2026 path) and the s. 44(4)(a) cap, amounts as amended by the Income Tax (Amendment)
Act No. 2 of 2026 (s. 48 $5,000 with child-income limit $5,000, s. 49 $5,000, s. 50 $10,000, cap $40,000).
Hand arithmetic, wages 60,000 at age 40: NIC 5 % x 60,000 = 3,000; s. 53 = min(3,000, 8,000, 6,000) = 3,000.
2025 key (no child deduction on that path): 60,000 - 25,000 - 3,000 = 32,000 -> 15 % x 15,000 + 20 % x 15,000
+ 30 % x 2,000 = 2,250 + 3,000 + 600 = 5,850. 2026 with a child aged 5: 32,000 - 5,000 = 27,000 -> 2,250 + 20 % x
12,000 = 4,650. Child aged 16, not a student: no deduction -> 5,850. -/
-- provenance: statute (ITA ss. 45, 48(1), 53, Sched. 5 para. 1, Sched. 6; Act No. 2 of 2026 s. 5 "a deduction of five thousand dollars")
#guard (out [] { id := "y25", year := 2025, adults := [{ age := 40, wages := 60000 }], children := [{ age := 5 }] }).incomeTax = 5850
-- provenance: statute (as above; 2026 key with one child aged 5: chargeable 27,000, tax 4,650)
#guard (out [] { id := "y26-s48", year := 2026, adults := [{ age := 40, wages := 60000 }], children := [{ age := 5 }] }).incomeTax = 4650
-- provenance: statute (s. 48(1)(b) "has not attained the age of sixteen years": a non-student aged 16 gets no deduction)
#guard (out [] { id := "y26-a16", year := 2026, adults := [{ age := 40, wages := 60000 }], children := [{ age := 16 }] }).incomeTax = 5850
-- provenance: statute (s. 49(2) as substituted by Act No. 2 of 2026 s. 6 "five thousand dollars in respect of any one child")
#guard childDeductionOne { age := 12 } (Lean.Json.mkObj [("student", Lean.Json.bool true)]) = 5000
-- provenance: statute (s. 48(1) as substituted by Act No. 2 of 2026 s. 5 "a deduction of five thousand dollars"; student under 10 -> s. 48)
#guard childDeductionOne { age := 9 } (Lean.Json.mkObj [("student", Lean.Json.bool true)]) = 5000
-- provenance: statute (s. 50(2) as substituted by Act No. 2 of 2026 s. 7 "ten thousand dollars in respect of any one person")
#guard childDeductionOne { age := 20 } (Lean.Json.mkObj [("universityStudent", Lean.Json.bool true)]) = 10000
-- provenance: statute (s. 48(2) as substituted by Act No. 2 of 2026 s. 5: excluded only if income "exceeds five thousand dollars")
#guard childDeductionOne { age := 5 } (Lean.Json.mkObj [("income", Lean.toJson (5000 : Int))]) = 5000
-- provenance: statute (s. 48(2): income 5,001 exceeds five thousand dollars -> no deduction)
#guard childDeductionOne { age := 5 } (Lean.Json.mkObj [("income", Lean.toJson (5001 : Int))]) = 0
/- s. 44(4)(a) cap 40,000 (Act No. 2 of 2026 s. 4). Wages 100,000 at age 40: NIC 5 % x 60,000 = 3,000; s. 53 = min(3,000,
8,000, 10,000) = 3,000. Child deductions 35,000: Parts 6-7 = 38,000 < 40,000 -> chargeable 100,000 - 25,000 - 38,000
= 37,000. Child deductions 45,000: 48,000 capped at 40,000 -> chargeable 100,000 - 25,000 - 40,000 = 35,000. -/
-- provenance: statute (s. 44(4)(a) "must not exceed forty thousand dollars"; below the cap)
#guard (person personalAllowance { age := 40, wages := 100000 } none 0 35000 true).chargeable = 37000
-- provenance: statute (s. 44(4)(a) "must not exceed forty thousand dollars"; above the cap)
#guard (person personalAllowance { age := 40, wages := 100000 } none 0 45000 true).chargeable = 35000

/- Pins for the NIC age range, the NIC ceiling, the s. 25(1)(k)(iii) exemption, the s. 49 age, the s. 53 one-tenth
limit and the s. 46 spouse allowance (2026 path; O9B, 13 Dec 2026). -/
-- provenance: statute (NIC Act Cap. 16.01 s. 26(1)(a) "is between the ages of 16 and 60", retirement age 65 by S.I. 102/2002 s. 2; age 15 is not insured -> 0)
#guard nicAnnual 15 30000 = 0
-- provenance: statute (NIC Act s. 26(1)(a), Sched. 2 "each be 5% of the total salary or wages": age 16, 5 % x 30,000 = 1,500)
#guard nicAnnual 16 30000 = 1500
-- provenance: statute (NIC Act Sched. 3 para. 1 "in excess of $60,000 per annum ... exempted": 5 % x min(61,234, 60,000) = 3,000; a ceiling 1 higher is below the rounding unit, 20 higher gives 3,001)
#guard nicAnnual 40 61234 = 3000
-- provenance: statute (ITA s. 25(1)(k)(iii), S.I. 225/2025 s. 2 "who has reached the age of sixty years the earned income up to a maximum of six thousand dollars": wages 7,345 -> exempt 6,000)
#guard seniorWageExemption 2026 (Lean.Json.mkObj [("national", Lean.Json.bool true), ("resident", Lean.Json.bool true)]) { age := 62, wages := 7345 } = 6000
-- provenance: statute (as above; wages 5,432 below the maximum -> exempt 5,432)
#guard seniorWageExemption 2026 (Lean.Json.mkObj [("national", Lean.Json.bool true), ("resident", Lean.Json.bool true)]) { age := 62, wages := 5432 } = 5432
-- provenance: statute (ITA s. 49(1)(a) "had attained the age of 10 years", s. 49(2) as substituted by Act No. 2 of 2026 s. 6 $5,000, no child-income limit: student aged 10 with income 6,000 -> 5,000; under s. 48(2) income 6,000 > 5,000 would give 0)
#guard childDeductionOne { age := 10 } (Lean.Json.mkObj [("student", Lean.Json.bool true), ("income", Lean.toJson (6000 : Int))]) = 5000
-- provenance: statute (ITA s. 49(1)(a): a student aged 9 with income 6,000 falls under s. 48(2) "exceeds five thousand dollars" -> 0)
#guard childDeductionOne { age := 9 } (Lean.Json.mkObj [("student", Lean.Json.bool true), ("income", Lean.toJson (6000 : Int))]) = 0
-- provenance: statute (ITA s. 53(2) "shall not exceed the lower of (a) one-tenth of his or her assessable income; or (b) eight thousand dollars": age 62, wages 7,000, exempt 6,000; NIC 5 % x 7,000 = 350; assessable 1,000, one-tenth 100; min(350, 8,000, 100) = 100)
#guard personBaseOtherDed { age := 62, wages := 7000 } none 6000 = 100
-- provenance: statute (ITA s. 46 "allowance of $1,500 in respect of his or her spouse", reduced "by $1 for each dollar of the excess" over $1,500: age 70, no wages (NIC 0); spouse income 1,234 -> 1,500)
#guard personBaseOtherDed { age := 70, wages := 0 } (some 1234) = 1500
-- provenance: statute (ITA s. 46 as above: spouse income 2,345, excess 845 -> 1,500 - 845 = 655)
#guard personBaseOtherDed { age := 70, wages := 0 } (some 2345) = 655

end LcTax
