import AlGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# AL 2025: Social family not reached (grade C)

* 2200 Employer social contributions and payroll taxes (Ligji nr. 7703 për sigurimet shoqërore (punëdhënësi)): tried not read in the P4 pass (no dated employer rates with quotes in the 1.x model or fetched texts); would unlock: the act's 2025 employer rates and ceilings (official consolidation or the 1.x model's parameters with quotes)


## 2200 Kontributet e punëdhënësit (sigurime shoqërore 15 %, shëndetësore 1,7 %) (gap pass, grade A)
Source: Fletorja Zyrtare / QBZ consolidated text (qbz.gov.al); read from lexifina/albania-law `udhezim/2014/1209-23/pika-010.md` (commit 8c6902f57c, e74b696411, in force 30.12.2024, 2.5.2025).
* pika 10.3: employer social insurance 15 % (sickness 0,18 %, maternity 0,83 %, pension 12,79 %, work accident 0,30 %, unemployment 0,90 %) and employer health insurance 1,7 % without ceiling
* Ligji 7703 neni 10: the base runs from the minimum wage to a maximum set by VKM (the 2025 maximum is not in the repository: not applied)
* Hand check: wages 1 200 000 lekë: 180 000 + 20 400 = 200 400
-/

namespace AlGlobal.Social
open TaxKernel TaxKernel.Global

/-- VKM 77/2015 Kreu III pika 4 (a), employees under 87 hours a month: "23.3% të pagës bruto ... ku pjesa e
punëdhënësit të jetë 13.9% dhe pjesa e të punësuarit 9.4%" (bp). -/
def under87EmployerBp : Int := 1390

def gxc0 : Contribution := Contribution.withContribId ( { name := "Kontributi i sigurimeve shoqërore (punëdhënësi)", sched := Schedule.flat 1500 }) ⟨"AlGlobal.Social.gxc0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem gxc0_valid : TaxKernel.Contribution.wf gxc0 = true := by decide
def gxc1 : Contribution := { name := "Kontributi i sigurimit të detyrueshëm të kujdesit shëndetësor (punëdhënësi)", sched := Schedule.flat 170 }

-- provenance: property (well-formedness of the parameter record)
theorem gxc1_valid : TaxKernel.Contribution.wf gxc1 = true := by decide

def gxContribs : List (Contribution × Oecd × String) :=
  [(gxc0, .sscEmployer, "Ligji 7703/1993 neni 10; Udhëzimi 23/2014 pika 10.3: punëdhënësi 15 % (sëmundje 0,18, barrë 0,83, pension 12,79, aksident 0,30, papunësi 0,90)"),  (gxc1, .sscEmployer, "Udhëzimi 23/2014 pika 10.3: punëdhënësi 1,7 % (pa tavan)")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def gxHouseholdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    -- VKM 77/2015 III.1, III.3: with `adults[].monthsPaid` stated the employer's base is not less than the minimum
    -- monthly wage (40 000 lekë in 2025, 50 000 lekë from 1 January 2026) for each month paid.
    let j := ((TaxKernel.K.«adults».arr g.household.raw)[i]?).getD Lean.Json.null
    let mp := TaxKernel.K.«monthsPaid».int j
    let base := if 1 ≤ mp && mp ≤ 12 then max a.wages (mp * (if g.year ≤ 2025 then AlTax.minWage else AlTax.minWage2026)) else a.wages
    -- Ligji 7703/1993 neni 10 and VKM 77/2015 III.3 (a): the employer's 15 % social contribution is computed on not
    -- more than the maximum monthly wage (176 416 lekë to 31 December 2025, 186 416 lekë from 1 January 2026); the
    -- 1,7 % health contribution has no maximum. Applied for each month paid when `adults[].monthsPaid` is stated.
    let cap : Int := mp * (if g.year ≤ 2025 then AlTax.maxWage else AlTax.maxWage2026)
    gxContribs.map fun (c, o, st) =>
      charge o c.name a.wages (fun _ => if 1 ≤ mp && mp ≤ 12 && c.isContrib gxc0 then min base cap else base)
        (fun x => if TaxKernel.K.«alUnder87Hours».bool j && c.isContrib gxc0 then divR .halfUp (under87EmployerBp * x) 10000 else c.amount x)
        (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def gxCompanyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  gxContribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

/-- model review, 2 Dec 2026. VKM Nr. 77, datë 28.1.2015, Kreu III (held `AL_vkm77.pdf`): pika 6 "I vetëpunësuari ... të
paguajë për vete një kontribut të detyrueshëm për sigurimet shoqërore, në masën 23% të pagës, por jo më pak se paga
minimale mujore dhe sipas përcaktimit të vetë personit, deri në nivelin e pagës maksimale"; pika 7 "... për sigurimin e
kujdesit shëndetësor, në masën 3.4% të dyfishit të pagës minimale mujore". Minimum monthly wage for contributions:
40,000 lekë to 31.12.2025, 50,000 lekë from 1 January 2026 (Tax Administration notice of 14.1.2026, held
`AL_limits_2026.html`). The compulsory minimum is charged for 12 months (a higher chosen base is not an input);
self-employed in agriculture (own scheme) and unpaid family members (pika 8-9) not modelled. Returns (social, health). -/
def selfMinimum (year : Nat) : Int × Int :=
  let minWage : Int := if year ≤ 2025 then AlTax.minWage else AlTax.minWage2026
  (12 * (minWage * 23 / 100), 12 * (2 * minWage * 34 / 1000))

def selfCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.selfEmployment)).flatMap fun (_, i) =>
    let (s0, h) := selfMinimum g.year
    -- Ligji 7703/1993 neni 15/1 (shtuar me ligjin 64/2023): "Përjashtohen nga detyrimi për të paguar kontributet e
    -- detyrueshme të sigurimeve shoqërore përfituesit e pensionit të pleqërisë, që vetëpunësohen si të vetëm në
    -- sektorin privat." Stated by `adults[].alOldAgePensionerSoleSelfEmployed`; the health contribution stays due.
    let j := ((TaxKernel.K.«adults».arr g.household.raw)[i]?).getD Lean.Json.null
    let s : Int := if TaxKernel.K.«alOldAgePensionerSoleSelfEmployed».bool j then 0 else s0
    [flatCharge .sscSelf "Kontributi i sigurimeve shoqërore (i vetëpunësuari, 23 % e pagës minimale)" s (level := .social)
       (event := s!"adult {i + 1}") (statute := "VKM Nr. 77/2015 Kreu III pika 6: 23 % of the wage, not less than the minimum monthly wage (40,000 lekë in 2025, 50,000 lekë from 1.1.2026), 12 months"),
     flatCharge .sscSelf "Kontributi i sigurimit shëndetësor (i vetëpunësuari, 3,4 % e dyfishit të pagës minimale)" h (level := .social)
       (event := s!"adult {i + 1}") (statute := "VKM Nr. 77/2015 Kreu III pika 7: 3.4 % of twice the minimum monthly wage, 12 months")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard selfMinimum 2026 == (138000, 40800)
#guard selfMinimum 2025 == (110400, 32640)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200 employer contributions (gap pass)", covers := [.sscEmployer],
     run := fun args g prev =>
       gxHouseholdCharges g ++ gxCompanyCharges g },
   { name := "2300 self-employed contributions (minimum)", covers := [.sscSelf],
     run := fun args g prev => selfCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["AL 2200 gap pass: Kontributet e punëdhënësit (sigurime shoqërore 15 %, shëndetësore 1,7 %) (A, QBZ consolidated versions in force in 2025 (via lexifina/albania-law))"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) || (g.entity == .company && g.company.payroll > 0) then ["2200 AL: the maximum base for the 15 % social insurance contribution (set by VKM; the 2025 amount was not read) is not applied, so high wages are overcharged"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["2200 (gap pass): company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gxc0.amount 1200000 == 180000
#guard gxc0.amount 10000000 == 1500000
#guard gxc1.amount 1200000 == 20400
#guard gxc1.amount 10000000 == 170000

-- O3C literal pins: begin
-- provenance: statute (Udhëzimi 23/2014 pika 10.3 employer 15 % + 1.7 %; Ligji 7703 neni 10 maximum 186 416 a month in 2026): wages 3 456 789 with monthsPaid 13 (outside 1..12): no per-month cap, 15 % x 3 456 789 = 518 518.35 -> 518 518, 1.7 % = 58 765.41 -> 58 765 (capped at 13 months x 186 416 it would be 363 511)
#guard (gxHouseholdCharges { id := "o3c", year := 2026, household := { id := "o3c", year := 2026, adults := [{ wages := 3456789 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("monthsPaid", 13)]])] } }).map (·.due) == [518518, 58765]
-- provenance: statute (law/AL_vkm77.txt sha256 9adeac755338ae70, VKM 77/2015 III pika 4(a): "punëdhënësit të jetë 13.9%"): under 87 hours, wages 1 234 567: 13.9 % = 171 604.81 -> halfUp 171 605; health 1.7 % = 20 987.64 -> 20 987
#guard (gxHouseholdCharges { id := "o3c", year := 2026, household := { id := "o3c", year := 2026, adults := [{ wages := 1234567 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("alUnder87Hours", Lean.Json.bool true)]])] } }).map (·.due) == [171605, 20987]
-- O3C literal pins: end

end AlGlobal.Social
