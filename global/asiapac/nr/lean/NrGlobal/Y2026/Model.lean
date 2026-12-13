import NrGlobal.Model
import TaxKernel.Extra38

/-!
# Nauru: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/nr.json` (reviewer M3: nauru-law RONLAW reprints: EST Act 2014 of 2026-05-12, Customs Tariff Act 2014 of 2024-06-14). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `asiapac/nr/nr_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x, EST) | same (A): EST Act Schedule (1)-(2) unchanged (reprint 2026-05-12) |
| 1200 family | same (A) for the services tax on non-residents (Schedule (4)(c)); business profits and non-resident tax C (dropped by c_check) |
| 2200 employer superannuation | added for 2026 (A): Naoero Superannuation Act 2018 ss. 4, 22, 23, 28, 50A, Sch. 1-2; Act 49 of 2025 ss. 2, 6, 7 (5 % Jan 2026; 10 % from 1 Feb 2026) |
| 5121 import excise | same: Customs Tariff Act Schedule 1, official print 23 November 2026 |
| 5123 customs | same for the tariff items read; grade C for uncomputed items |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.
-/

namespace NrGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((NrGlobal.model.families.filter fun f => ["1200 corporate income tax and withholding", "5121 import excise (Customs Tariff Act 2014)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Import duty (Customs Tariff Act 2014)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

/--
Naoero Superannuation Act 2018 (renamed from Nauru Superannuation Act 2018 by Act 21 of 2026 s. 5, opn 12 May 2026),
official RONLAW consolidation in force 2026-05-12 (`world/B14-pacific/nr/law/gl_nsa2018.txt`, SHA-256
`4f4e974bb3962206cbc614c11dff401e507fd67a99232eafcaf35f3ca9aa5e0b`), and Nauru Superannuation (Amendment) Act 2025
(No. 49 of 2025, certified 23 Dec 2025, `https://ronlaw.gov.nr/assets/docs/acts/2025/Nauru%20Superannuation%20%28Amendment%29%20Act%202025.pdf`,
held PDF `world/B14-pacific/nr/law/nsa_amend_2025.pdf` SHA-256 `898041de1c385e29f7b85b6660573c98967a8184d1ffda5b9b58bb22a48cb74d`):
* s. 4: "‘basic salary or wages’ means any salary or wages paid to any employee before any other benefits are included or any deductions made to the salary or wages";
  "‘employer contribution’ means a mandatory contribution to the Naoero Super Scheme as required by this Act, made by an employer at the contribution rate".
* s. 22(1): "An employee is eligible to become a member if he or she: (a) is in a contract of service with an employer; (b) is a resident individual; and (c) is aged 18 years and above."
* s. 22(3): "An employer shall pay contributions to the Naoero Super Scheme in accordance with this Act."
* s. 23: "A non resident individual employed in the Republic is exempt from making mandatory contribution to the Naoero Super Scheme."
* s. 28(1)-(4): "This Section applies to an employer who is required to make mandatory contributions to the Naoero Super Scheme at the contribution rate in addition to the member’s basic salary or wages. ... The amount of any employer mandatory contribution is calculated on the member’s basic salary or wages multiplied by the contribution rate. The amount of employer mandatory contribution shall be based on the actual basic salary or wages."
* s. 50A(1), (4) and Schedule 2 (as substituted by Act 49 of 2025 s. 7, opn 1 Feb 2026): an employer is exempt if all shareholders/partners/beneficial owners or sole trader are Naoero citizens AND the business employs no more than 5 employees, has annual gross turnover not exceeding $10,000, and holds assets not exceeding $5,000 in value (input flag `nrSuperEmployerExempt`, default `false`).
* Schedule 1 (a) (as amended by Act 49 of 2025 ss. 2, 6):
  - Act 49 of 2025 s. 2: "This Act commences on 1 Febuary 2026, after it has been certified by the Speaker."
  - Act 49 of 2025 s. 6: "Schedule 1 is amended in item (a) by deleting '5%' and substituting with '10%'."
  - Schedule 1 (a) in force from 1 Feb 2026: "Employer contribution rate – 10%".
  For calendar year 2026, pay periods in January 2026 (1 monthly, 2 fortnightly, 4 weekly) carry 5 % (500 bp),
  and pay periods from 1 February 2026 onward (11 monthly, 24 fortnightly, 48 weekly) carry 10 % (1000 bp).
-/
def employerSuperPreFebPeriods (p : String) : Nat :=
  if p == "weekly" then 4 else if p == "fortnightly" then 2 else 1

/-- Employer superannuation contribution rate in basis points for pay period index `i` (0-based) in calendar 2026. -/
def employerSuperRate26 (p : String) (i : Nat) : Int :=
  if i < employerSuperPreFebPeriods p then 500 else 1000

/-- Annual 2026 employer mandatory contribution (whole AUD) for `w` annual basic salary/wages paid evenly across
    `NrTax.periods p` pay periods: 5 % in January 2026, 10 % from 1 February 2026 (Act 49 of 2025 ss. 2, 6). -/
def employerSuperYear26 (p : String) (w : Int) : Int :=
  if w ≤ 0 then 0 else
  divR .halfUp (perPeriodIdx (NrTax.periods p) (fun i m => divR .halfUp (employerSuperRate26 p i * m) BP) (w * 100)) 100

/-- Schedule 2 small-employer exemption flag (`nrSuperEmployerExempt`, default `false`). -/
def isEmployerSuperExempt (g : CanonGlobal) : Bool :=
  (g.household.bool? "nrSuperEmployerExempt").getD false

/-- Unsupported notes for 2026 employer superannuation when required pay-period facts are absent. -/
def employerSuperUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
    let resident := (g.household.bool? "resident").getD true
    let p := (g.household.str? "payPeriod").getD "monthly"
    if !isEmployerSuperExempt g && !NrTax.isStandardPeriod p && g.household.adults.any (NrTax.eligibleForSuper resident) then
      ["2200 Naoero Super Scheme employer contribution: actual basic pay by period is required for nonstandard pay periods (Naoero Superannuation Act 2018 ss. 4, 28); not assessed (grade C)"]
    else []

def employerSuperFamily26 : Family :=
  { name := "2200 Naoero Super Scheme employer mandatory contribution", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let resident := (g.household.bool? "resident").getD true
      let p := (g.household.str? "payPeriod").getD "monthly"
      if isEmployerSuperExempt g || !NrTax.isStandardPeriod p then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if !NrTax.eligibleForSuper resident a then none else
        some (charge .sscEmployer "Naoero Super Scheme (employer)" a.wages pos (employerSuperYear26 p)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "Naoero Superannuation Act 2018 ss. 4, 22, 23, 28, 50A, Sch. 1-2; Nauru Superannuation (Amendment) Act 2025 (No. 49 of 2025) ss. 2, 6, 7: 5 % Jan 2026, 10 % from 1 Feb 2026 on resident employees aged 18+ unless Sch. 2 exempt")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerSuperYear26 "monthly" 55440 == 5313
#guard employerSuperYear26 "monthly" 110880 == 10626
#guard employerSuperYear26 "monthly" 221760 == 21252
#guard employerSuperYear26 "monthly" 554400 == 53130
#guard employerSuperYear26 "fortnightly" 104000 == 10000
#guard employerSuperYear26 "weekly" 52000 == 5000
#guard employerSuperYear26 "monthly" 0 == 0

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Business profits tax" then "; 2026: List screen (reviewer R14, on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (research B; builder B13: charges no longer dropped)" else (if ch.tax.startsWith "Non-resident tax (Business Tax Act 2016 s. 13)" then "; 2026: List screen (reviewer R14, on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (research B; builder B13: charges no longer dropped)" else "; 2026: EST Act 2014 Schedule (4)(c) services tax 20 % on non-residents' service fees: Schedule notes end with SL 3 of 2023 in the reprint of 2026-05-12; Act 21 of 2026 touches only the preamble, s 3, 7, 9 wording (reviewer M3, A)")) } })
  | "5121 import excise (Customs Tariff Act 2014)" =>
    .same "Customs Tariff Act 2014 Schedule 1, RONLAW Service 6 print 23 November 2026; the 12 May 2026 amendment changes the country name, not these tariff items"
  | "5123 customs import duty (Customs Tariff Act 2014)" =>
    .same "Customs Act Schedule 1 import duty not amended in 2025-26: RONLAW index of Acts (39 in 2025, 36 in 2026) and subsidiary legislation screened (research nr 3, reviewer R14, B); only project exemption notices and the Customs (Conditional Prohibited Imports) Order 2026 (tobacco import prohibition, not a rate change; its date not read)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Employment and Services Tax Act 2014 Schedule (1)-(2) in the RONLAW reprint of 2026-05-12: resident 0 % to $9,240 a month / $4,257 a fortnight / $2,129 a week, 20 % above; expatriates of the Republic 0 % to $20,000; no 2025-26 note on the Schedule (Act 21 of 2026 changes only the preamble and the wording of s 3, 7, 9); employee superannuation 5 % unchanged under Naoero Superannuation Act 2018 Sch. 1 (b) (employer contribution modelled under 2200: 5 % Jan 2026, 10 % from 1 Feb 2026 under Act 49 of 2025 ss. 2, 6) (reviewer M3, A)",
    families := familyYear,
    absent := [{ oecd := .vat, why := "List screen (reviewer R14, on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (builder B13)" }, { oecd := .payroll, why := "List screen (reviewer R14, on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (builder B13)" }, { oecd := .propertyRecurrent, why := "List screen (reviewer R14, on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (builder B13)" }, { oecd := .wealth, why := "List screen (reviewer R14, on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (builder B13)" }, { oecd := .estate, why := "List screen (reviewer R14, on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (builder B13)" }, { oecd := .transactions, why := "List screen (reviewer R14, on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (builder B13)" }],
    notes := ["Nauru 2026: kernel 2.10.0 dated model; family statuses in NrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ employerSuperUnsupported26 g ++ (if NrGlobal.Corporate.isNonresident g || NrGlobal.Corporate.isPartnershipOrTrust g then NrGlobal.Corporate.unsupported args g else []) ++ (NrGlobal.Consumption.classifiedExciseUnknown g ++ NrGlobal.Consumption.nrDutyUnknown g) }

/-- Business profits tax of a resident individual (2 Dec 2026). Business Tax Act 2016 s. 11 (1): «a tax to be known
as "business profits tax" is imposed for each tax year at the rate or rates specified in Schedule 1 on a person
conducting business that has taxable income for the year»; Schedule 1 (1) (a) (as substituted by SL 15 of 2018 and
amended to Act 21 of 2026): «for a resident individual, is: $0 – $250,000 0%; Above $250,000 20%». `selfEmployment`
is the taxable income of the business. The small business tax of s. 12 is for non-resident individuals and is not
applied. -/
def individualBusinessTax (profit : Int) : Int := divR .down (2000 * pos (profit - 250000)) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard individualBusinessTax 250000 == 0 ∧ individualBusinessTax 300000 == 10000 ∧ individualBusinessTax 40000 == 0

def individualBusinessFamily26 : Family :=
  { name := "1100 Business profits tax of a resident individual", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        some (charge .pit "Business profits tax of a resident individual" a.selfEmployment pos individualBusinessTax
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Business Tax Act 2016 s. 11, Schedule 1 (1) (a): resident individual, 0 % of taxable income to $250,000, 20 % above")) }

def model : GlobalModel :=
  { NrGlobal.model.forYear plan with
    families := (NrGlobal.model.forYear plan).families ++ [individualBusinessFamily26, employerSuperFamily26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 corporate income tax and withholding"].all fun n => (NrGlobal.model.families.filter (·.name == n)).length == 1
end NrGlobal.Y2026

namespace NrGlobal
open TaxKernel TaxKernel.Global

/-- Nauru with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end NrGlobal
