import ToGlobal.Model
import ToGlobal.FamilyIds

/-!
# Tonga: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/c2025/to.json` entry 1 (research K). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/to_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | same (B): no 2025-2026 amendment to Income Tax Act or NRBF Act |
| 2200 employer social contributions | added (`ToGlobal.Social.family26`): NRBF Act (Cap. 8.08) ss. 2, 19-21, Second Schedule (employer 7.5 %) |
| 5121 Excise tax | same (B): no 2025-2026 excise order in the ago.gov.to captures (research K) |
| 1200 corporate income tax and withholding | same (B) |
| 5111 Consumption Tax | same (B) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace ToGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((ToGlobal.model.families.filter fun f => ["5121 Excise tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on payments to non-residents", "Income tax on companies", "Consumption Tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise tax" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: no excise order among the ago.gov.to 2025-2026 captures (research K to 1, B; currency after 2022 not proven): tobacco TOP 750/580 per kg, fuel 75 seniti per litre" } })
  | "1200 corporate income tax and withholding" =>
    .same "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund o ...; Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund o ... (builder B13, B)"
  | "5111 Consumption Tax" =>
    .same "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (research B; builder B13)",
    families := familyYear,
    extra := [ToGlobal.Social.family26],
    absent := [{ oecd := .payroll, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }, { oecd := .propertyRecurrent, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }, { oecd := .wealth, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }, { oecd := .estate, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }, { oecd := .transactions, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }],
    notes := ["Tonga 2026: kernel 2.10.0 dated model; family statuses in ToGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := ToGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ToGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5121 Excise tax"].all fun n => (ToGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard ToGlobal.model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some ToGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some ToGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "5121 Excise tax" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ ToGlobal.model.families, f.name = "5121 Excise tax" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Withholding tax on payments to non-residents", "Income tax on companies", "Consumption Tax"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [ToGlobal.Consumption.families, ToGlobal.Corporate.families, ToGlobal.Other.families, ToGlobal.Social.families, ToGlobal.base, ToGlobal.model, GlobalModel.ofCountry, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_map, List.forall_mem_filter, List.forall_mem_flatMap, List.forall_mem_ite, exciseRuleCharges])
  all_goals (try simp [ExciseRule.toCharge_tax, ToGlobal.Consumption.exciseRules])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, ToGlobal.Consumption.exciseRules]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, ToGlobal.Consumption.exciseRules]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, ToGlobal.Consumption.exciseRules]))

end L057D15

end ToGlobal.Y2026

namespace ToGlobal
open TaxKernel TaxKernel.Global

/-- Tonga with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

-- provenance: property (L057 reviewer D14: the typed family test agrees with the name test it replaced on every family of the base and 2026 models)
#guard (ToGlobal.model.families ++ ToGlobal.Y2026.model.families).all fun f => (f.name == "5121 Excise tax") == (f.id == some ToGlobal.FamilyIds.fam5121ExciseTax)

end ToGlobal
