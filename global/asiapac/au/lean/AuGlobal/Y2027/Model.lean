import AuGlobal.Model
import AuGlobal.Y2027.PitLine

/-!
# Australia: tax year 2027 (kernel 2.10.0 `GlobalModel.forYear`)

Research: `y2026/research/au.json` (ITRA 1986 compilation in force 2026-07-01: 2026-27 table; key 2027 = income year 2026-27, PLAN.md fiscal-year rule). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/au27_cfg.json`.

| 2025 family | 2027 |
|---|---|
| PIT (1.x) | changed: income year 2026-27, first rate 15 % (copy AuTax27, build/b3/au_patch27.py); Medicare thresholds, MLS, FTB, HELP kept at 2025-26 (B) | `Y2027.PitLine` |
| 1200 corporate | company tax kept (ITRA s 23, compilation 2026-07-01), withholding C |
| event families (GST, excise, duties, customs) | unknown: events dated in 2027 are after the window (2026-11-22) |
| payroll, land tax, stacked income | unknown |
| 1200 CIT + WHT | unchanged (fifth session, reviewer D) |
| 1100 stacked CGT | unchanged law (50 % discount; Div 119 from 2027-28): rebuilt on this key's PIT (withStack) |
-/

namespace AuGlobal.Y2027
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "Income Tax Rates Act 1986 s 23 (30 % / 25 % base rate entity) unchanged in the compilation in force 2026-07-01, which governs income year 2026-27; non-resident WHT: Income Tax (Dividends, Interest and Royalties Withholding Tax) Act 1974 latest version 1992-12-24 in australia-law (30 / 10 / 30 %), not touched by the TLA (Tax Reform No. 1) Act 2026 (reviewer D, A)"
  | "1100 income stacked on the 1.x income tax" => .replace AuGlobal.Y2027.stacked27
  | "3000 payroll taxes" =>
    .same "Payroll Tax Act 2007 (NSW): 5.45 %, threshold $1.2M for 2025-26 and 2026-27 (research reviewer H errata, A; builder 4)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2027,
    pit := .line (fun args c => AuGlobal.Y2027.pitLine27 args c.raw) AuGlobal.Y2027.evidence,
    families := familyYear,
    extra := [AuGlobal.Property.ratesF],
    absent := [{ oecd := .sscEmployer, why := "Superannuation Guarantee (Administration) Act 1992 latest version 2022-02-23 in australia-law: super guarantee (12 % from 2025-26) stays a non-tax payment to private funds; no social security contributions (reviewer D, A)" }],
    notes := ["Australia 2027: kernel 2.10.0 dated model; family statuses in AuGlobal/Y2027/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ["PIT 2026-27: Medicare levy low-income thresholds, MLS tiers, FTB rates, HELP bands and the concessional cap not read for 2026-27: 2025-26 values applied (grade B)"] }

def model : GlobalModel := AuGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (AuGlobal.model.families.filter plan.isUnknown).map (·.name) == ["4100 land tax (NSW)", "4400 transfer duty (NSW)", "5111 GST; 5121 excise", "5123 customs import duty (WTO IDB 2025)"]
#guard model.year == "2027"

end AuGlobal.Y2027
