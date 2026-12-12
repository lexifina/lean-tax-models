import CaGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Canada 2025 (Ontario): employer CPP and EI (2200), Ontario Employer Health Tax (3000)

Sources (Justice Laws, current consolidations; Ontario e-Laws): Canada Pension Plan (C-8), Employment Insurance Act
(E-5.6), Employer Health Tax Act R.S.O. 1990 c. E.11 (consolidation from 2025-11-27 with dated provisions).
* **CPP s. 9 (1)**: the employer's base contribution is "the contribution rate for employers for the year" times the
  same earnings as the employee's (s. 8), the employer and employee rates being equal; s. 9 (1.1), (1.2) the first and
  second additional contributions likewise. The 1.x model computes each employee's CPP (`cppBaseCents`,
  `cppEnhancedCents`): the employer pays the same amounts.
* **EI Act s. 68**: "an employer shall pay a premium equal to 1.4 times the employees' premiums" (1.x `eiCents`).
* **EHT Act s. 2 (2) (c)**: "a rate of 1.95 per cent" where Ontario remuneration exceeds $400,000; the exemption of an
  eligible employer is "$1,000,000 for a year in the nine-year period consisting of 2020 to 2028" (eligible: payroll
  up to $5,000,000). Below $1,000,000 nothing is due, so for a company the tax is 1.95 % × (payroll − exemption).
  For a household's wages the employer's payroll is unknown: not charged (listed).
-/

namespace CaGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon CaGlobal

/-- Employer CPP and EI per adult, from the 1.x model's own per-person lines (cents → dollars, down). -/
def employerOf (p : Lean.Json) : Int × Int :=
  (divR .down (TaxKernel.K.«cppBaseCents».int p + TaxKernel.K.«cppEnhancedCents».int p) 100, divR .down (14 * TaxKernel.K.«eiCents».int p) 1000)

def personsOf (j : Lean.Json) : List Lean.Json :=
  match j.getObjVal? TaxKernel.K.«detail».name with
  | .ok d => (TaxKernel.K.«persons».arr d).toList
  | _ => []

/-- Company headline calculation for 2025: equally paid, ordinarily insured employees.
CPP Act s. 9 (1), (1.1), (1.2); EI Act s. 68. CRA 2025 annual tables:
https://www.canada.ca/en/revenue-agency/services/tax/businesses/topics/payroll/payroll-deductions-contributions/canada-pension-plan-cpp/cpp-contribution-rates-maximums-exemptions.html
https://www.canada.ca/en/revenue-agency/services/tax/businesses/topics/payroll/calculating-deductions/making-deductions/second-additional-cpp-contribution-rates-maximums.html
https://www.canada.ca/en/revenue-agency/services/tax/businesses/topics/payroll/payroll-deductions-contributions/employment-insurance-ei/ei-premium-rates-maximums.html
The exemption and ceilings are per employee; wages are assumed equal over the full year.
Amounts aggregate before the global interface's whole-dollar rounding. -/
def companyEmployer2025 (payroll : Int) (employees : Nat) : Int × Int :=
  if employees == 0 then (0, 0) else
  let n : Int := Int.ofNat employees
  let w := pos payroll
  let first := pos (min w (71300 * n) - 3500 * n)
  let second := pos (min w (81200 * n) - 71300 * n)
  (divR .down (595 * first + 400 * second) BP,
   divR .down (164 * 14 * min w (65700 * n)) (10 * BP))

def sscF : Family :=
  { name := "2200 employer CPP and EI", covers := [.sscEmployer],
    run := fun args g _ =>
      if g.entity == .company then
        if g.year != 2025 || g.company.employees == 0 then [] else
        let amounts := companyEmployer2025 g.company.payroll g.company.employees
        [flatCharge .sscEmployer "CPP employer contribution" amounts.1 (event := "payroll") (level := .social)
           (statute := "Canada Pension Plan s. 9; CRA 2025: 5.95% above 3500 to 71300 and CPP2 4% to 81200 per employee"),
         flatCharge .sscEmployer "EI employer premium" amounts.2 (event := "payroll") (level := .social)
           (statute := "Employment Insurance Act s. 68; CRA 2025: 1.4 times 1.64% to 65700 per employee")]
      else
      let ps := personsOf (base.pit args g.household)
      (ps.zipIdx.filter fun (p, _) => (employerOf p).1 + (employerOf p).2 > 0).flatMap fun (p, i) =>
        [flatCharge .sscEmployer "CPP employer contribution" (employerOf p).1 (event := s!"adult {i + 1}") (level := .social)
           (bearer := .employer) (statute := "Canada Pension Plan s. 9 (1), (1.1), (1.2): equal to the employee's (1.x model)"),
         flatCharge .sscEmployer "EI employer premium" (employerOf p).2 (event := s!"adult {i + 1}") (level := .social)
           (bearer := .employer) (statute := "Employment Insurance Act s. 68: 1.4 × the employee's premium (1.x model)")] }

/-- EHT on a company's Ontario payroll: 1.95 % above the $1,000,000 exemption of an eligible employer (payroll up to
$5,000,000); a larger employer has no exemption. -/
def eht (payroll : Int) : Int :=
  divR .down (195 * pos (payroll - (if payroll ≤ 5000000 then 1000000 else 0))) BP

/-- Associated employers, years after 2024. EHT Act s. 2.1 (3.1), (4.0.1)-(4.0.4) (e-Laws consolidation, S.O. 2024,
c. 20, Sched. 6): (4.0.1) "The exemption amount of an employer to whom subsection (3.1) applies is the lesser of,
(a) the sum of each amount allocated to the employer under an agreement referred to in subsection (4.0.2); and (b) the
amount that would be the employer's exemption amount for the year under subsection (2) if that employer were not
associated"; (4.0.2) the group may allocate "an exemption amount that does not exceed the highest exemption amount"
of any of them; (4.0.3) "If the aggregate of the total Ontario remuneration paid during a year by a group of
associated employers is more than the exemption threshold for the group, the exemption amount that the group may
allocate is nil." Inputs: `company.payrollGroupWages` (Ontario remuneration of the other associated employers) and
`company.ehtExemptionAllocated` (the amount the agreement gives this employer). With the group stated and no
allocation stated the exemption is nil: (4.0.4) "If no amounts are allocated to an employer to whom subsection (3.1)
applies for a year, the employer's exemption amount for the year is nil." -/
def ehtGroup (payroll group : Int) (alloc : Option Int) : Int :=
  let total := payroll + group
  let ex : Int := if total > 5000000 then 0
    else min 1000000 (match alloc with
      | some a => max 0 a
      | none => 0)
  divR .down (195 * pos (payroll - ex)) BP
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ehtGroup 1663200 1663200 none == 32432 ∧ ehtGroup 3000000 3000000 none == 58500 ∧ ehtGroup 1663200 1663200 (some 1000000) == 12932 ∧ ehtGroup 1663200 1663200 (some 500000) == 22682

/-- The employment is in Ontario: the stated work or employer province, else the household's province other than
Alberta (the model's Ontario default). -/
def ehtOntarioWork (g : CanonGlobal) (i : Nat) : Bool :=
  let h := g.household.raw
  let a := (TaxKernel.K.«adults».arr h).getD i Lean.Json.null
  let work := TaxKernel.K.«workProvince».str a
  let employer := TaxKernel.K.«employerProvince».str a
  let shared := TaxKernel.K.«employerProvince».str h
  if work != "" then work == "ON"
  else if employer != "" then employer == "ON"
  else if shared != "" then shared == "ON"
  else TaxKernel.K.«provinceDec31».str h != "AB"

/-- A household line: the tax depends on the employer's total Ontario remuneration for the year (EHT Act s. 2 (2),
s. 2.1), which a wage alone does not state. With `household.employerOntarioPayroll` (that total) the employer's tax
on it (`eht`: 1.95 %, less the $1,000,000 exemption where the total is at most $5,000,000; s. 2.1 (2): "the exemption
amount of the employer for the year is nil" above it) is attributed to each Ontario wage in proportion. -/
def ehtHousehold (g : CanonGlobal) : List Charge :=
  let payroll := TaxKernel.K.«employerOntarioPayroll».int g.household.raw
  if payroll ≤ 0 then [] else
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    let w := min (pos a.wages) payroll
    if w == 0 || !ehtOntarioWork g i then none else
    some (flatCharge .payroll "Employer Health Tax (Ontario)" (divR .down (eht payroll * w) payroll) (base := w)
      (event := s!"adult {i + 1}") (level := .state) (bearer := .employer)
      (statute := "EHT Act s. 2 (2) (c) 1.95 %; s. 2.1: exemption $1,000,000 (2020-2028), nil where the employer's total Ontario remuneration exceeds $5,000,000; the employer's tax on household.employerOntarioPayroll attributed to this wage in proportion"))

def ehtF : Family :=
  { name := "3000 Ontario Employer Health Tax", covers := [.payroll],
    run := fun _ g _ => if g.entity != .company then ehtHousehold g else
      let co := g.raw.getObjValD TaxKernel.K.«company».name
      let grp := TaxKernel.K.«payrollGroupWages».int co
      if grp > 0 then
        let alloc : Option Int := (co.getObjValAs? Int "ehtExemptionAllocated").toOption
        [charge .payroll "Employer Health Tax (Ontario)" g.company.payroll id (fun p => ehtGroup p grp alloc) (event := "payroll") (level := .state)
          (statute := "EHT Act s. 2 (2) (c) 1.95 %; s. 2.1 (3.1), (4.0.1)-(4.0.4): one exemption of $1,000,000 for the group of associated employers, nil where the group's Ontario remuneration exceeds $5,000,000 or no amount is allocated to this employer (company.payrollGroupWages, company.ehtExemptionAllocated)")]
      else
      [charge .payroll "Employer Health Tax (Ontario)" g.company.payroll id eht (event := "payroll") (level := .state)
        (statute := "EHT Act s. 2 (2) (c) 1.95 %; exemption $1,000,000 (2020-2028)")] }

/-- 2025 fix (builder 5, research reviewer I c2025/ca.json entry 18): WSIB premiums (Workplace Safety and Insurance Act,
1997 s. 81: the Board sets the premium rates). wsib.ca 2025 premium rates (secondary, grade B): the average premium
rate "$1.25 per $100 of insurable payroll", on each worker's insurable earnings up to the maximum insurable earnings
"$117,000"; for a household's wages the employer's class (A to P, 0.18 to 3.52 per $100) is not an input, so the
average rate is available only when --ca-wsib-average-reference is selected, without experience adjustment. The default leaves the actual assessment unpriced. Rounded down to whole dollars. -/
def wsib (rateBp cap w : Int) : Int := divR .down (rateBp * min (pos w) cap) BP

/-- Ontario WSIA 1997 s. 81 applies to an Ontario employment assessment;
Alberta Workers' Compensation Act s. 14(1) applies to industries in Alberta.
Official Alberta King’s Printer W-15, current 2025-12-18:
https://kings-printer.alberta.ca/documents/Acts/W15.pdf, SHA256
39d28505f1a0d1e6689d9ea201e76a2fa4c904b8c8efec1ff1eb9face4075968.
The explicit work/employer province wins; absent that fact, an Alberta residence
alone cannot establish Ontario employment for the optional Ontario average. -/
def wsibOntarioWork (g : CanonGlobal) (i : Nat) : Bool :=
  let h := g.household.raw
  let a := (TaxKernel.K.«adults».arr h).getD i Lean.Json.null
  let work := TaxKernel.K.«workProvince».str a
  let employer := TaxKernel.K.«employerProvince».str a
  let shared := TaxKernel.K.«employerProvince».str h
  if work != "" then work == "ON"
  else if employer != "" then employer == "ON"
  else if shared != "" then shared == "ON"
  else TaxKernel.K.«provinceDec31».str h != "AB"

/-- Ontario WSIB policy 14-02-08, Appendix I, published 2024-12-05; applies to
2025/2026: "stock options when a taxable benefit" and "before any deductions".
https://www.wsib.ca/en/operational-policy-manual/determining-insurable-earnings
Held owncab/wsib_14_02_08.html, SHA256
4156e8eb5f081453bc4ddac59a4dc7cb94d5671f0333592ac4b4a8ecab289766.
ITA s.7(1.1) defers the declared CCPC benefit until disposal; s.110(1)(d)
deductibility does not reduce gross insurable earnings. -/
def wsibTaxableOption (a : Lean.Json) (key : String) : Int :=
  if TaxKernel.K.«stockOptionCcpc».bool a && !TaxKernel.K.«stockOptionSharesSold».bool a then 0
  else pos (intField a key)

def wsibEarnings (g : CanonGlobal) (i : Nat) : Int :=
  let a := (TaxKernel.K.«adults».arr g.household.raw).getD i Lean.Json.null
  -- The employeeShareBenefit concept adds its amount to stockOptionBenefit once.
  -- WSIB policy 14-02-08 Appendix I (2024-12-05), Ontario, both 2025/2026:
  -- "company car where the employer makes an automobile available for the employee’s personal use".
  -- The s.6(2) assessed benefit enters once; companyCarListPrice is converted by its concept.
  -- The household JSON is read raw here: the alias is not yet applied, so the declared
  -- employeeShareBenefit (ITA s.7(1) benefit, WSIB 14-02-08 App. I "stock options when a taxable benefit") is added too.
  pos (TaxKernel.K.«wages».int a) + wsibTaxableOption a "stockOptionBenefit"
    + wsibTaxableOption a "employeeShareBenefit"
    + pos (TaxKernel.K.«companyCarStandbyBenefit».int a)

def wsibHasEarnings (g : CanonGlobal) (i : Nat) : Bool :=
  let a := (TaxKernel.K.«adults».arr g.household.raw).getD i Lean.Json.null
  wsibEarnings g i > 0 || wsibTaxableOption a "employeeShareBenefit" > 0
    || TaxKernel.K.«companyCarListPrice».int a > 0

def wsibFor (rateBp cap : Int) (st : String) : Family :=
  { name := "2200 WSIB premiums", covers := [.sscEmployer],
    run := fun args g _ => if g.entity == .company || !(args.contains "--ca-wsib-average-reference") then [] else
      (g.household.adults.zipIdx.filter fun (_, i) => wsibEarnings g i > 0 && wsibOntarioWork g i).map fun (_, i) =>
        flatCharge .sscEmployer "WSIB premium (Ontario)" (wsib rateBp cap (wsibEarnings g i)) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := st ++ "; WSIB policy 14-02-08 Appendix I: gross taxable stock-option and automobile benefits included")
          (base := min (wsibEarnings g i) cap) }

def wsibF : Family := wsibFor 125 117000 "WSIA 1997 s. 81; WSIB 2025 premium rates: average $1.25 per $100 of insurable earnings to $117,000 (secondary)"

/-- Ontario WSIA81(3)-(5),82-83,87(1),88(1): annual employer-specific rate/method.
Official e-Laws consolidation2026-11-23, unchanged provisions in2025/2026:
https://www.ontario.ca/laws/statute/97w16; rawSHA256
 ea89269828bd94cf1796843107e37a600ced8ca94ad31ef3cb6ae0501046ffb5.
"The rates may vary for each individual industry or plant"; "in accordance with the notice".
WSIB2025/2026 annual pages call their rates "average" and state that the individual
rate reflects experience. URLs/hashes/conditions: owners/CA/wsib_scope.json. -/
def wsibNote (y : String) (args : List String) (g : CanonGlobal) : List String :=
  when (g.entity != .company && (g.household.adults.zipIdx).any (fun (_, i) => wsibHasEarnings g i))
    (if args.contains "--ca-wsib-average-reference" then
      if (g.household.adults.zipIdx).any (fun (_, i) => wsibHasEarnings g i && wsibOntarioWork g i) then
        s!"2200 WSIB premiums {y}: explicitly selected Ontario average-premium reference; employer coverage, class and experience assessment are not inputs, so this is not the employer's statutory liability (grade B)"
      else s!"2200 WSIB premiums {y}: Ontario employment not indicated; no Ontario average premium charged"
     else s!"2200 WSIB premiums {y}: actual assessment unpriced; WSIA81,82-83,87-88 require employer coverage and annual rate/method facts. The average-premium reference requires --ca-wsib-average-reference (grade C)")

def families : List Family := [sscF, ehtF, wsibF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.payroll > 0 && (g.year != 2025 || g.company.employees == 0)) "company: employer CPP/EI on its payroll need per-employee earnings: not computed (household lines carry them)"
  ++ when (g.year == 2025 && g.entity == .company && g.company.payroll > 0 && g.company.employees > 0) "company CPP/EI: equal annual earnings per employee; all full-year ordinarily insured adults aged 18-64 in Ontario. Unequal pay, pension elections, partial years, exempt employment and reduced EI premium plans are not represented; WSIB is not computed for companies."
  ++ when (g.entity != .company && g.household.adults.any (·.wages > 0) && TaxKernel.K.«employerOntarioPayroll».int g.household.raw ≤ 0) "Ontario EHT on a household's wages: the employer's total payroll is not known: not charged (state household.employerOntarioPayroll)"
  ++ wsibNote "2025" args g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard eht 900000 == 0
#guard eht 3000000 == 39000
#guard eht 6000000 == 117000
#guard employerOf (Lean.Json.mkObj [("cppBaseCents", Lean.toJson (335610 : Int)), ("cppEnhancedCents", Lean.toJson (102600 : Int)), ("eiCents", Lean.toJson (107748 : Int))]) == (4382, 1508)

-- 2025 fix guards (builder 5): WSIB 1.25 % to $117,000: 60,000 -> 750; 117,000 -> 1,462; 150,000 -> 1,462
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wsib 125 117000 60000 == 750
#guard wsib 125 117000 117000 == 1462
#guard wsib 125 117000 150000 == 1462
#guard wsib 125 117000 0 == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard companyEmployer2025 120000 2 == (6723, 2755)
#guard companyEmployer2025 200000 2 == (8860, 3016)
#guard companyEmployer2025 3500 1 == (0, 80)
#guard companyEmployer2025 50000 0 == (0, 0)

end CaGlobal.Social
