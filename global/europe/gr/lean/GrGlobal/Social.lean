import GrGlobal.Pit
import TaxKernel.WellFormed

/-!
# GR 2025: employer social contributions (2200) and payroll taxes (3000)

Source: PwC Worldwide Tax Summaries, Greece, Individual - Other taxes (an archived copy 2025-06-17; `gr/law/pwc_indother_wb2025.txt`), facts only; e-ΕΦΚΑ εγκύκλιος 38/2024 of 24.12.2024 (health branch from 1.1.2025, ν. 5162/2024 art. 12 amending ν. 4387/2016 art. 41 par. 1; read in the reproduction on taxheaven.gr, the e-efka.gov.gr PDF path 404) and εγκύκλιος 40/2024 (`gr/law/efka_egk40_2024.pdf`, the same cut for public-sector staff).
* PwC (facts): from 1 January 2025 employee 13,37 % and employer 21,79 %, total 35,16 %; for 2025 the e-ΕΦΚΑ main-fund contributions stop at a monthly pay of 7 572,62 EUR
* Εγκύκλιος 38/2024 (κοινές επιχειρήσεις, from 1.1.2025): sickness in kind 3,80 % employer / 1,65 % employee, in cash 0,25 % / 0,40 % (a cut of 0,50 point each side, ν. 5162/2024 art. 12)
* Convention (declared): an ordinary private-sector employee (κοινές επιχειρήσεις, not heavy and unhealthy work, not construction); annual pay treated as 12 monthly instalments; statutory ceiling is per month (ν. 4387/2016 art. 38 par. 2: "μηνιαίας ασφαλιστικής εισφοράς"); yearly ceiling is 12 x 7 572,62 = 90 871 EUR
* Under-25 employer subsidy (ν. 4583/2018 art. 86 par. 1, ΦΕΚ Α' 212/18.12.2018): "πρόγραμμα επιδότησης μηνιαίων ασφαλιστικών εισφορών των μισθωτών του ιδιωτικού τομέα ηλικίας έως είκοσι πέντε (25) ετών. Η επιδότηση του ΕΦΚΑ αφορά τις εργοδοτικές εισφορές για κύρια σύνταξη σε ποσοστό 6,66% επί των μεικτών αποδοχών του εργαζομένου." Subsidy reduces employer primary-pension contribution by 6,66 pp; net employer rate = 21,79 % − 6,66 % = 15,13 %. Held official copy: `gr/law/fek_a212_2018_n4583_art86.pdf`. Year in force: from 1.1.2019; JRC EUROMOD EL_2025 applies in 2025. Conditions modelled: age < 25 (integer annual age); conditions not modelled: qualifying employment contract, APD/compliance, monthly earnings count (yemmy).
-/

namespace GrGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Εισφορές εργοδότη μισθωτών ιδιωτικού τομέα (e-ΕΦΚΑ, ΔΥΠΑ)", sched := Schedule.flat 2179, ceiling := 90871 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide

/-- Under-25 employer contribution: 21,79 % − 6,66 % subsidy (ν. 4583/2018 art. 86 par. 1) = 15,13 %. -/
def c0u25 : Contribution := { c0 with sched := Schedule.flat 1513 }

-- provenance: property (well-formedness of the parameter record)
theorem c0u25_valid : TaxKernel.Contribution.wf c0u25 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "ν. 4387/2016 as amended by ν. 5162/2024 (ΦΕΚ Α' 198/05.12.2024) art. 12: employer 21,79 % from 1.1.2025 (PwC, facts); health branch 3,80 % + 0,25 % employer (e-ΕΦΚΑ εγκύκλιος 38/2024); monthly ceiling 7 572,62 EUR")]

def contribsU25 : List (Contribution × Oecd × String) :=
  [(c0u25, .sscEmployer, "ν. 4583/2018 art. 86 par. 1 (ΦΕΚ Α' 212/18.12.2018): under-25 employer subsidy 6,66 % on primary pension → net 15,13 % (21,79 − 6,66); ceiling 7 572,62 EUR/month (ν. 4387/2016 art. 38 par. 2)")]

/-- ν.4387/2016 art.38(1), replaced by ν.4670/2020 art.34 (FEK A 43/28.02.2020 p.32): «επί των πάσης φύσεως αποδοχών».
    Documented insurable in-kind remuneration (cents) for adult i (0-indexed); 0 for PD62/2025 art.152(1) voluntary operational supply. -/
def inKindCents (g : CanonGlobal) (i : Nat) : Int :=
  pos ((g.household.int? ("gr_insurableBenefitInKindCents" ++ if i == 0 then "1" else "2")).getD 0)

/-- Employer contribution on cash wages (EUR) plus documented insurable in-kind remuneration (cents).
    When inKind ≤ 0, delegates directly to `c.amount wagesEur`. -/
def amountWithInKind (c : Contribution) (wagesEur inKind : Int) : Int :=
  if inKind ≤ 0 then c.amount wagesEur else
  let baseCents := pos wagesEur * 100 + inKind
  let cap := if c.ceiling < 0 then baseCents else min baseCents (c.ceiling * 100)
  divR .down (c.sched.ticks cap) (100 * BP)

/-- On the household's insurable remuneration (cash wages plus documented insurable in-kind remuneration): each adult, each contribution (borne by the employer).
    Adults under 25 (integer annual age) attract the reduced rate under ν. 4583/2018 art. 86 par. 1. -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, i) => 0 < a.wages || 0 < inKindCents g i)).flatMap fun (a, i) =>
    let ik := inKindCents g i
    let base := if ik ≤ 0 then a.wages else (pos a.wages * 100 + ik) / 100
    let cs := if a.age < 25 then contribsU25 else contribs
    cs.map fun (c, o, st) =>
      charge o c.name base id (fun _ => amountWithInKind c a.wages ik) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["GR 2200/3000: PwC capture 2025-06-17 (rates from 1.1.2025); e-ΕΦΚΑ εγκύκλιος 38/2024; under-25 subsidy ν. 4583/2018 art. 86"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.zipIdx.any (fun (a, i) => 0 < a.wages || 0 < inKindCents g i) then ["2200 GR: the employer rate is the 2025 total for ordinary employees (heavy and unhealthy work +3,60 %, construction and other packages not modelled); the ceiling applied over 12 monthly instalments (ν. 4387/2016 art. 38 par. 2: monthly ceiling); under-25 rate 15,13 % (ν. 4583/2018 art. 86 par. 1)"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 10895
#guard c0.amount 200000 == 19800
#guard c0u25.amount 50000 == 7565
#guard c0u25.amount 200000 == 13748
#guard amountWithInKind c0 7471 0 == 1627
#guard amountWithInKind c0 7471 9960 == 1649
#guard amountWithInKind c0 20389 0 == 4442
#guard amountWithInKind c0 20389 228580 == 4940
#guard amountWithInKind c0 0 100000 == 217
#guard amountWithInKind c0 90800 50000 == c0.amount 200000
#guard amountWithInKind c0u25 7471 9960 == 1145

end GrGlobal.Social
