import TaxKernel.Global2
import MwGlobal.Model
import MwGlobal.Y2026.Vat
import MwGlobal.Y2026.Corp

/-!
# MW: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mw.json` (rows of build/bB15/gap_snapshot.json) by builder B15. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mw_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5121 Excise duty | same (B): None touches the modelled lines: beer 2203.00.90 40 %, wine 2204.21.10 95 %, spirits 110 %, sweetened waters 2202.10 10  |
| 4400 Stamp duty on conveyances or transfers on sale of any property (K3 per K100 of the consideration, charged on the purchaser) | same (B): 2026-27 Budget Policy Statement (27.2.2026), paras 118-142, the complete list of tax measures for the budget (grade B: t |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.
-/

namespace MwGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MwGlobal.model.families.filter fun f => ["5121 Excise duty", "4400 Stamp duty on conveyances or transfers on sale of any property (K3 per K100 of the consideration, charged on the purchaser)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Income tax on companies", "Value added tax", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise duty" => .replace [MwGlobal.scopedExcise (fun _ => MwGlobal.Y2026.Corp.accises26)]
  | "1200 Income tax on companies" => .replace [MwGlobal.Y2026.Corp.corporate26]
  | "4400 Stamp duty on conveyances or transfers on sale of any property (K3 per K100 of the consideration, charged on the purchaser)" => .same "2026-27 Budget Policy Statement (27.2.2026), paras 118-142, the complete list of tax measures for the budget (grade B: the speech's complete list of measures is the evidence; the enacting Acts Nos 3-6 of 2026 were published 14.4.2026, and their MalawiLII pages answer a Cloudflare challenge to le ... (Reviewer R17; builder B15, B)"
  | "5111 Value added tax" =>
    .replace [MwGlobal.scopedBasketVat MwGlobal.Y2026.vat26 (fun _ => MwGlobal.Y2026.vatX26)]
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Taxation Act Eleventh Schedule as amended by Act No. 36 of 2025 s. 6 (c) (https://malawilii.org/akn/mw/act/2025/36/eng@2025-12-30, read by reviewer R17, A): PAYE 0 % to K170,000 a month, 30 % to K1,570,000, 35 % to K10,000,000, 40 % above; non-employment 0 % to K2,040,000, 30 % above: the 2025 model's scales; the 2026-27 Budget Policy Statement (27.2.2026) paras 37, 118-142 changes none of them (y2026/research/mw.json pit). Not applied (carried forward, 2026 unverified (Y26, 2026-11-26)): from 1.4.2026 residential rent bears a 15 % final withholding tax and listed-share disposals 2 % of gross proceeds (Act No. 3 of 2026, text not read); the employee pension contribution is the 2025 rule",
    families := familyYear,
    absent := [],
    notes := ["MW 2026: kernel 2.10.0 dated model; family statuses in MwGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (MwGlobal.Y2026.vatNotes26 g) ++ MwGlobal.Y2026.Corp.notes26 g ++ MwGlobal.calendarDutyNotes g ++ MwGlobal.vehicleExciseNotes g ++ MwGlobal.socialNotes g ++ MwGlobal.exciseScopeNotes g ++ MwGlobal.scheduledVatNotes g }

def model : GlobalModel := MwGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end MwGlobal.Y2026

namespace MwGlobal
open TaxKernel TaxKernel.Global

/-- MW with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MwGlobal
