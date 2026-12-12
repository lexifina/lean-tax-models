import GdGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Grenada 2025: employer National Insurance (2200)

Source: National Insurance (Collection of Contributions) Regulations (Cap. 205) Schedule as amended by S.R.O. 43 of 2023
(in force 1 January 2024; the 1.x builder's reading): Part I (the employer's rows) 7 % from 1 January 2025; Part II
(employee) 6 %; Part III maximum insurable earnings "January 1, 2024 | $1,200 per week or $5,200 per month". The Part I
principal Cap. 205 copy labels Part I "Employers" and lists 1 % to $5,000 a month for employees under 16 and
employees who have attained 60. Official Cap. 205 and S.R.O. 43/2023 copies, URLs and hashes in GdTax/Basic.lean.
Collection Regulations Cap. 205 regulation 4(1) says “in respect of each weekly
or monthly period ... for which an employee receives earnings” and “in relation to
the wages or earnings paid to the employee during or immediately after the end of
that period”. A company annual payroll total has no employee count, ages or period
amounts, so it cannot support one computed employer contribution. Official Cap. 205:
https://laws.gov.gd/index.php/chapters/n-203-216/1319-cap205-national-insurance-act/download,
held PDF SHA-256 78d91048fb5607b91d4e53bcd8002482bffd483ebd473f790aac04e49d49294f.
-/

namespace GdGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def ni : Contribution := Contribution.flatCapped "National Insurance (employer)" 700 (5200 * 12)

-- provenance: property (well-formedness of the parameter record)
theorem ni_valid : TaxKernel.Contribution.wf ni = true := by decide
def niOuterAge : Contribution := Contribution.flatCapped "National Insurance (employer)" 100 (5000 * 12)

-- provenance: property (well-formedness of the parameter record)
theorem niOuterAge_valid : TaxKernel.Contribution.wf niOuterAge = true := by decide
def mainStatute : String := "NI (Collection of Contributions) Regs Cap. 205 Sched. Part I (S.R.O. 43/2023): 7 % from 1 Jan 2025 to $5,200 a month (Part III)"
def outerAgeStatute : String := "NI (Collection of Contributions) Regs Cap. 205 Sched. Part I: under 16 or age 60 and above, 1 % to $5,000 a month (2014 row, unchanged by S.R.O. 43/2023)"
def standardF : Family := employerFamily "2200 National Insurance employer" [ni] mainStatute
def sscRun (args : List String) (g : CanonGlobal) (prior : List Charge) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter fun (a, i) =>
    a.wages > 0 && boolField ((TaxKernel.K.«adults».arr g.household.raw).getD i Lean.Json.null) "resident" true).map fun (a, i) =>
    let c := if a.age < 16 then niOuterAge else if a.age < 60 then ni else niOuterAge
    let s := if a.age < 16 then outerAgeStatute else if a.age < 60 then mainStatute else outerAgeStatute
    charge .sscEmployer c.name a.wages id (fun b => c.amount b)
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := s)
/-- S.R.O. 21/2023 regs. 6–9 and Sch. II: 13% of current-year insurable profit,
    limited by the annual combined employment and self-employment contribution maximum. -/
def selfNIRun (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    let rawAdult := (TaxKernel.K.«adults».arr g.household.raw).getD i Lean.Json.null
    if a.selfEmployment > 0 && a.age > 16 && a.age < 60 && TaxKernel.K.«resident».bool rawAdult true then
      let wagePaid := (GdTax.person a).ni + ni.amount a.wages
      some (charge .sscSelf "National Insurance (self-employed)" (pos a.selfEmployment)
        (fun b => min (pos b) (5200 * 12))
        (fun b => min (divR .down (1300 * b) 10000) (pos (8112 - wagePaid)))
        (event := s!"adult {i + 1}") (level := .social) (bearer := .entity)
        (statute := "NI (Self-Employed Persons) Regs S.R.O. 21/2023 regs. 6–9, Sch. II; Collection Regs S.R.O. 43/2023 Parts I–III: 13% in 2025, annual maximum XCD 8,112 across employment and self-employment"))
    else none

def sscF : Family := { standardF with covers := [.sscEmployer, .sscSelf], run := fun args g prior => sscRun args g prior ++ selfNIRun g }

def families : List Family := [sscF]

def absent : List Absent :=
  []

def notes : List String := []

def age16SelfEmploymentUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .household &&
    g.household.adults.zipIdx.any (fun (a, i) =>
      a.selfEmployment > 0 && a.age == 16 &&
      boolField ((TaxKernel.K.«adults».arr g.household.raw).getD i Lean.Json.null) "resident" true))
    "Self-employed National Insurance age 16 boundary not computed: S.R.O. 21/2023 regulation 6 requires a person over the age of sixteen; the integer age input does not establish the date within that year"

def nonresidentPITUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .household && GdTax.hasExplicitNonresidentIncome g.household)
    "income tax for an individual marked nonresident is not computed: Income Tax Act Cap. 149 ss. 7(5), 8(b) and 10(1)(a) require Grenada-source and charging-route facts, while s. 42A(1) reserves the statutory deduction for residents; annual wages or trade income do not establish the nonresident charge"

def nonresidentNIUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .household && GdTax.hasExplicitUnknownEmployedNI g.household)
    "employed National Insurance for an adult marked nonresident is not computed: National Insurance Act Cap. 205 ss. 24(1), 26(2) require insured-person status; income-tax residence does not establish registration, prescribed ordinary residence, work location or an outside-employment exception"

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.payroll > 0) "company employer National Insurance on annual aggregate payroll not computed: Collection Regulations Cap. 205 reg. 4(1) requires wages by employee and pay period, and S.R.O. 43/2023 Parts I and III require each employee age class and period maximum"
  ++ when (g.household.adults.any fun a => a.selfEmployment > 0) "self-employed NI: annual net trade profit treated as current-year insurable earnings; ordinary Grenada residence assumed for resident household input; adult resident=false leaves the condition uncomputed"
  ++ age16SelfEmploymentUnsupported g
  ++ nonresidentPITUnsupported g
  ++ nonresidentNIUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ni.amount 50000 == 3500
#guard ni.amount 100000 == 4368
#guard niOuterAge.amount 60000 == 600
#guard niOuterAge.amount 100000 == 600

end GdGlobal.Social
