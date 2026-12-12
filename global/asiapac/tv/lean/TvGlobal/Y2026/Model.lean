import TaxKernel.Global2
import TvGlobal.Model

/-!
# TV: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/tv.json` (rows of build/bB13/gap_snapshot.json) by builder B13. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/tv_cfg.json`.
Updated (fixq_gs71, TV-02): added 2026 employer National Provident Fund contribution (`TvGlobal.Social.family26`, 10 % under Provident Fund Act Cap. 32.08 s. 12 and Contributions Regulations Cap. 32.08.4 Schedule 1 para 2) and removed `.sscEmployer` from 2026 `absent`.

| 2025 family | 2026 |
|---|---|

-/

namespace TvGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax on resident companies (30 %) (reviewer G2)" => .replace [TvGlobal.G2Company2.family26]
  | "1200 Non-resident withholding (Schedule 5) (reviewer G2)" => .replace [TvGlobal.G2Company3.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Income Tax Act rates and the National Provident Fund rate not amended. (research B; builder B13)",
    families := familyYear,
    extra := [TvGlobal.Social.family26],
    absent := [{ oecd := .payroll, why := "List screen (reviewer R14, on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year). (builder B13)" },
               { oecd := .propertyRecurrent, why := "List screen (reviewer R14, on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year). (builder B13)" },
               { oecd := .wealth, why := "List screen (reviewer R14, on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year). (builder B13)" },
               { oecd := .estate, why := "List screen (reviewer R14, on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year). (builder B13)" },
               { oecd := .transactions, why := "List screen (reviewer R14, on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year). (builder B13)" }],
    notes := ["TV 2026: kernel 2.10.0 dated model; family statuses in TvGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => TvGlobal.G2Company3.notes26 g ++ TvGlobal.G2Company2.notes26 g ++ [] }

def model : GlobalModel := TvGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TvGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end TvGlobal.Y2026

namespace TvGlobal
open TaxKernel TaxKernel.Global

/-- TV with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end TvGlobal
