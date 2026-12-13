import WsGlobal.Model

/-!
# Samoa: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ws.json` and `y2026/c2025/ws.json` entry 3 (research K). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ws_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (grade C) |
| 5121 Excise tax (cigarettes) | same (B): no later amending Act found (research K) |
| all other families | unknown (grade C) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace WsGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((WsGlobal.model.families.filter fun f => ["5121 Excise tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Final withholding on interest (15 %)", "Withholding tax on payments to non-residents", "Income tax on companies", "Stamp duty on conveyances (Schedule item 10)", "Value added goods and services tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise tax" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: no later Excise Tax Rates amendment in the 2025 re-upload set of samoa acts (research K ws 3, B): cigarettes $296.96 per 1000" } })
  | "1100 rental income allocation" => .same "Income Tax Act 2012 ss 9, 16, 41; Schedule 1(1), Revenue IS01 republished October 2026"
  | "1100 dated wage receipts" => .same "Income Tax Act 2012 ss 59-61 and Schedule 1(7); Revenue IS02 republished October 2026"
  | "1200 corporate income tax and withholding" =>
    .same "Budget screen (reviewer R18): the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Inc ...; Budget screen (reviewer R18): the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Inc ... (builder X2, B)"
  | "1100 capital income (final/schedular)" =>
    .same "MfR IS01 (republished 9.10.2026): dividends paid by a resident company are not taxed in the shareholder’s hands; final 15 % on interest to resident individuals not touched. (builder X2, B)"
  | "4400 transfer duties on property" =>
    .same "Budget screen (reviewer R18): the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates maintained in both; the only new measures are a Waste Levy on selected imports (PET bottles, aluminium can ... (builder X2, B)"
  | "5111 Value Added Goods and Services Tax" =>
    .same "Budget screen (reviewer R18): the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates maintained in both; the only new measures are a Waste Levy on selected imports (PET bottles, aluminium can ... (builder X2, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "ACC levy: neither Budget Address lists any change to it (the ACC site acc.org.ws does not resolve from the build server). (research B; builder B17)",
    families := familyYear,
    extra := [WsGlobal.Social.family26],
    absent := [{ oecd := .payroll, why := "Budget screen (reviewer R18): the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates mainta ... (builder X2)" }, { oecd := .propertyRecurrent, why := "Budget screen (reviewer R18): the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates mainta ... (builder X2)" }, { oecd := .wealth, why := "Budget screen (reviewer R18): the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates mainta ... (builder X2)" }, { oecd := .estate, why := "Budget screen (reviewer R18): the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates mainta ... (builder X2)" }],
    notes := ["Samoa 2026: kernel 2.10.0 dated model; family statuses in WsGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (WsGlobal.Consumption.unsupportedExcise g) ++ (WsGlobal.Capital.unsupported args g) ++ (WsGlobal.Corporate.unsupported args g) ++ (WsGlobal.Social.unsupported args g) ++ (WsGlobal.Property.shareTransferNotes g) }

def model : GlobalModel := WsGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (WsGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5121 Excise tax"].all fun n => (WsGlobal.model.families.filter (·.name == n)).length == 1
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "5121 Excise tax" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ WsGlobal.model.families, f.name = "5121 Excise tax" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Final withholding on interest (15 %)", "Withholding tax on payments to non-residents", "Income tax on companies", "Stamp duty on conveyances (Schedule item 10)", "Value added goods and services tax"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [WsGlobal.Capital.families, WsGlobal.Consumption.families, WsGlobal.Corporate.families, WsGlobal.Other.families, WsGlobal.Property.families, WsGlobal.Social.families, WsGlobal.base, WsGlobal.model, GlobalModel.ofCountry, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  obtain ⟨r, hr, e⟩ := WsGlobal.Consumption.exciseCharges_tax _ c hc
  rw [e]
  have h := WsGlobal.Consumption.exciseRules_name r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain h | h | h | h | h | h | h | h | h := h <;> rw [h] <;> simp

end L057D15

end WsGlobal.Y2026

namespace WsGlobal
open TaxKernel TaxKernel.Global

/-- Samoa with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end WsGlobal
