import TaxKernel.Global2
import MhGlobal.Model
import MhGlobal.Y2026.PitLine
import MhGlobal.Y2026.Corporate
import MhGlobal.Y2026.RegisteredBusiness

/-!
# MH: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mh.json` (rows of build/bB12/gap_snapshot.json) by builder B12. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mh_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 2200 employer social contributions | same (B): Social Security Act 1990 not amended (employer 8 %). (builder B12, B) |
| 5120 import duties (specific) | same (A): P.L. 2025-39 adds s. 209A (sporting equipment exempt) and P.L. 2026-69 (from 13.4.2026) allows betelnut imports subject  |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace MhGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MhGlobal.model.families.filter fun f => ["2200 employer social contributions", "5120 import duties (specific)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Non-resident tax (Income Tax Act 1989 § 117)", "Tax on gross revenues (§ 109)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 employer social contributions" => .same "Social Security Act 1990 not amended (employer 8 %). (builder B12, B)"
  | "5120 import duties (specific)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: P.L. 2025-39 adds s. 209A (sporting equipment exempt) and P.L. 2026-69 (from 13.4.2026) allows betelnut imports subject to import duty at Schedule 1 rates: neither touches a modelled line. (builder B12, A)" } })
  | "1200 corporate income tax and withholding" =>
    .replace MhGlobal.ServiceFees.families26
  | "5111 Consumption tax (12 %) (reviewer G2)" => .replace [MhGlobal.Y2026.RegisteredBusiness.vatFamily]
  | "1200 Net profit tax (Net Profit Tax Act 2025) (reviewer G2)" => .replace [MhGlobal.Y2026.RegisteredBusiness.profitFamily]
  | "5121 Excise tax (Excise Tax Act 2025) (reviewer G2)" => .replace [MhGlobal.G2Excise3.family26]
  | "1100 Land lease income" => .replace [MhGlobal.LandLease.family26]
  | "Health Fund contributions" => .replace [MhGlobal.HealthFund.family26]
  | "Sole-trader social contributions" => .replace [MhGlobal.SoleTrade.family26]
  | "Individual business receipts and taxable income" => .replace [MhGlobal.PersonalTrade.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Income Tax Act 1989 s. 103 (1): 8 % on the first $866.67 a month, 12 % above, all of 2026 (P.L. 2025-34 from 1.10.2025, re-enacted by P.L. 2026-68); s. 103 (3): the 2025 cliff January-March 2026, from April 2026 (P.L. 2026-68, certified 1.4.2026) the first $693.33 a month exempt for every employee, the 8 % band counted on gross wages (switch mhExemption2026 = bandsOnNet); social security 8 % unchanged; 2026-only copy MhGlobal/Y2026/Pit (build/bB16/mh_patch26.py) (research mh pit, reviewer R9, A; builder B16, B: the band reading)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Complete list screen (reviewer R9): Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). (builder B12)" },
               { oecd := .propertyRecurrent, why := "Complete list screen (reviewer R9): Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). (builder B12)" },
               { oecd := .wealth, why := "Complete list screen (reviewer R9): Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). (builder B12)" },
               { oecd := .estate, why := "Complete list screen (reviewer R9): Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). (builder B12)" },
               { oecd := .transactions, why := "Complete list screen (reviewer R9): Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). (builder B12)" }],
    notes := ["MH 2026: kernel 2.10.0 dated model; family statuses in MhGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MhGlobal.PersonalTrade.notes26 g ++ MhGlobal.SoleTrade.notes26 g ++ MhGlobal.Y2026.FinancialVat.inputNotes g ++ MhGlobal.Consumption.importNotes g ++ MhGlobal.SoleTrade.wageHealthNotes g ++ MhGlobal.LandLease.notes26 g ++ MhGlobal.G2Excise3.notes26 g ++ MhGlobal.Y2026.RegisteredBusiness.profitNotes g ++ MhGlobal.Y2026.RegisteredBusiness.vatNotes g ++ [] ++ droppedNotes args g ++ (MhGlobal.ServiceFees.notes true g) }

/-- Tax on gross revenues of a business (2 Dec 2026). Income Tax Act 1989 (48 MIRC Ch. 1) § 109: «a tax of $80 per
year upon that portion of the amount of gross revenues earned by every business ... which does not exceed $10,000 per
year; and ... a tax of three percent (3%) per year upon that portion ... which is in excess of $10,000 per year».
The Net Profit Tax Act, 2025 (48 MIRC Ch. 7) § 748 repeals that Part and § 749 (2) applies the new Chapter «to tax
years commencing on or after October 1, 2026», so the 2026 key keeps § 109. `adults[].businessRevenue` is the gross
revenue of the business; where it is not stated the profit (`selfEmployment`) stands for it (the revenue is at least
the profit). -/
def grossRevenueTax (revenue : Int) : Int := if revenue ≤ 0 then 0 else 80 + divR .down (300 * pos (revenue - 10000)) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossRevenueTax 10000 == 80 ∧ grossRevenueTax 20000 == 380 ∧ grossRevenueTax 0 == 0

def grossRevenueFamily26 : Family :=
  { name := "1100 Tax on gross revenues of a business", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let adultsJ := ((g.household.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let stated := ((adultsJ.getD i Lean.Json.null).getObjValAs? Int "businessRevenue").toOption.getD 0
        let revenue := if stated > 0 then stated else a.selfEmployment
        if revenue ≤ 0 then none else
        some (charge .pit "Tax on gross revenues ($80 and 3 %)" revenue pos grossRevenueTax
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Income Tax Act 1989 § 109: $80 a year on gross revenues to $10,000 and 3 % on the excess; in force until the Net Profit Tax Act, 2025 applies (tax years commencing on or after 1 October 2026, § 749 (2))")) }

def model : GlobalModel :=
  { MhGlobal.model.forYear plan with
    families := (MhGlobal.model.forYear plan).families ++ [grossRevenueFamily26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MhGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5120 import duties (specific)"].all fun n => (MhGlobal.model.families.filter (·.name == n)).length == 1
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "5120 import duties (specific)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ MhGlobal.model.families, f.name = "5120 import duties (specific)" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Non-resident tax (Income Tax Act 1989 § 117)", "Tax on gross revenues (§ 109)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [MhGlobal.Capital.families, MhGlobal.Consumption.families, MhGlobal.Corporate.families, MhGlobal.Other.families, MhGlobal.Social.families, MhGlobal.base, MhGlobal.model, GlobalModel.ofCountry, MhGlobal.ServiceFees.families25, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  simp only [List.mem_append] at hc
  rcases hc with hc | hc
  · simp only [MhGlobal.Consumption.basketCharges, List.mem_map] at hc
    obtain ⟨s, _, rfl⟩ := hc
    simp [charge_tax]
  · simp only [MhGlobal.FoodEntry.charges, List.mem_filterMap] at hc
    obtain ⟨⟨e, i⟩, _, h⟩ := hc
    split at h <;> simp at h
    subst h
    simp [charge_tax]

end L057D15

end MhGlobal.Y2026

namespace MhGlobal
open TaxKernel TaxKernel.Global

/-- MH with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MhGlobal
