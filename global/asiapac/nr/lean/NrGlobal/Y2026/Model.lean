import NrGlobal.Model

/-!
# Nauru: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x, EST) | same: EST Act Schedule (1)-(2) unchanged (reprint 2026-05-12) |
| 1200 family | same for the services tax on non-residents (Schedule (4)(c)); business profits and non-resident tax C (dropped by c_check) |
| 5121 import excise | same: Customs Tariff Act Schedule 1, official print 23 November 2026 |
| 5123 customs | same for the tariff items read; incomplete for uncomputed items |
-/

namespace NrGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((NrGlobal.model.families.filter fun f => ["1200 corporate income tax and withholding", "5121 import excise (Customs Tariff Act 2014)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Import duty (Customs Tariff Act 2014)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" => .replace ((NrGlobal.model.families.filter (·.name == "1200 corporate income tax and withholding")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Import duty (Customs Tariff Act 2014)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Business profits tax" then "; 2026: List screen (on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (charges no longer dropped)" else (if ch.tax.startsWith "Non-resident tax (Business Tax Act 2016 s. 13)" then "; 2026: List screen (on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation. (charges no longer dropped)" else "; 2026: EST Act 2014 Schedule (4)(c) services tax 20 % on non-residents' service fees: Schedule notes end with SL 3 of 2023 in the reprint of 2026-05-12; Act 21 of 2026 touches only the preamble, s 3, 7, 9 wording")) } })
  | "5121 import excise (Customs Tariff Act 2014)" =>
    .same "Customs Tariff Act 2014 Schedule 1, RONLAW Service 6 print 23 November 2026; the 12 May 2026 amendment changes the country name, not these tariff items"
  | "5123 customs import duty (Customs Tariff Act 2014)" =>
    .same "Customs Act Schedule 1 import duty not amended in 2025-26: RONLAW index of Acts (39 in 2025, 36 in 2026) and subsidiary legislation screened; only project exemption notices and the Customs (Conditional Prohibited Imports) Order 2026 (tobacco import prohibition, not a rate change; its date not read)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Employment and Services Tax Act 2014 Schedule (1)-(2) in the RONLAW reprint of 2026-05-12: resident 0 % to $9,240 a month / $4,257 a fortnight / $2,129 a week, 20 % above; expatriates of the Republic 0 % to $20,000; no 2025-26 note on the Schedule (Act 21 of 2026 changes only the preamble and the wording of s 3, 7, 9); superannuation is not a tax here (Act 49 of 2025 raises the employer rate 5 -> 10 % from 1.2.2026, employee 5 % unchanged)",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "List screen (on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation." }, { oecd := .vat, why := "List screen (on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation." }, { oecd := .payroll, why := "List screen (on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation." }, { oecd := .propertyRecurrent, why := "List screen (on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation." }, { oecd := .wealth, why := "List screen (on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation." }, { oecd := .estate, why := "List screen (on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation." }, { oecd := .transactions, why := "List screen (on R9 fetches research/src/nr/r9/acts_2025.json, acts_2026.json, laws.json): RONLAW (ronlaw.gov.nr) index of Acts and subsidiary legislation." }],
    notes := ["Nauru 2026: kernel 2.10.0 dated model; family statuses in NrGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (if NrGlobal.Corporate.isNonresident g || NrGlobal.Corporate.isPartnershipOrTrust g then NrGlobal.Corporate.unsupported args g else []) ++ (NrGlobal.Consumption.classifiedExciseUnknown g ++ NrGlobal.Consumption.nrDutyUnknown g) }

/-- Business profits tax of a resident individual (2 Dec 2026). Business Tax Act 2016 s. 11 (1): «a tax to be known
as "business profits tax" is imposed for each tax year at the rate or rates specified in Schedule 1 on a person
conducting business that has taxable income for the year»; Schedule 1 (1) (a) (as substituted by SL 15 of 2018 and
amended to Act 21 of 2026): «for a resident individual, is: $0 – $250,000 0%; Above $250,000 20%». `selfEmployment`
is the taxable income of the business. The small business tax of s. 12 is for non-resident individuals and is not
applied. -/
def individualBusinessTax (profit : Int) : Int := divR .down (2000 * pos (profit - 250000)) BP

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
    families := (NrGlobal.model.forYear plan).families ++ [individualBusinessFamily26] }

#guard (NrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end NrGlobal.Y2026

namespace NrGlobal
open TaxKernel TaxKernel.Global

/-- Nauru with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end NrGlobal
