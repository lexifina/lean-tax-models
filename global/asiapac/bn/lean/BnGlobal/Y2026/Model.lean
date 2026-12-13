import BnGlobal.Model

/-!
# Brunei Darussalam: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/c2025/bn.json` entry 1 (research K). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bn_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | none (Brunei levies no personal income tax) |
| 5121 Excise duties | same (B): no amendment after 17.5.2023 on customs.gov.bn (research K) |
| 1200 corporate income tax and withholding | unknown (grade C) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.
-/

namespace BnGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((BnGlobal.model.families.filter fun f => ["5121 Excise duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise duties" => .same "customs.gov.bn media library (searches excise/duties/tariff/order/amendment/tobacco; uploads re-posted 3-4.2026) holds no duty amendment after the 17.5.2023 release (research K bn 1, B): cigarettes $0.25 per stick, beer $30 per decalitre"
  | "1200 corporate income tax and withholding" =>
    .same "Income Tax Act (Cap. 35), Revised Edition 2024, sections 10 and 35: https://www.agc.gov.bn/wp-content/uploads/2026/07/CAP-35-2024-ED-INCOME-TAX-ACT.pdf; official index and latest listed amendment reviewed for 2026"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Reviewer R6 bn pit (B): the NRS Act Cap. 273 Revised Edition 2024 s. 10(2) (8.5 % employee) is the edition TAP lists as current on 23.11.2026 (2026 revised editions listed for the Employee Trust and SCP acts); the Income Tax Act Schedule 2 individual rates remain empty as in the 2025 model (not re-read); no later NRS amendment seen; the 1.x (BnTax) has no year branch (builder B7)",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), corporate other taxes: the only employer contribution is the TAP National Retirement Sc ... (builder B13)" }, { oecd := .vat, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), individual and corporate other taxes: \"Brunei does not impose VAT or sales tax.\" Grade B. (builder B13)" }, { oecd := .payroll, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), corporate other taxes, payroll taxes: \"Brunei does not impose personal income tax on in ... (builder B13)" }, { oecd := .wealth, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), individual other taxes: \"There are no net wealth/worth taxes in Brunei.\" Grade B. (builder B13)" }, { oecd := .estate, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), individual other taxes: \"There are no inheritance, estate, or gift taxes in Brunei.\" Gr ... (builder B13)" }],
    notes := ["Brunei Darussalam 2026: kernel 2.10.0 dated model; family statuses in BnGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BnGlobal.model.unsupported args g ++ droppedNotes args g }

def model : GlobalModel := BnGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end BnGlobal.Y2026

namespace BnGlobal
open TaxKernel TaxKernel.Global

/-- Brunei Darussalam with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BnGlobal
