import BzGlobal.Model
import TaxKernel.Global2

/-!
# BZ: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/bz.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bz_cfg.json`.

| 2025 family | 2026 |
|---|---|
| GST, excise (alcohol, tobacco), income tax other persons + withholding, SS employer | unchanged (A) | same |
| PIT | unchanged (A) | |
| others | unknown | |
-/

namespace BzGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "General Sales Tax" =>
    .same "GST 12.5 % unchanged for 2026: schedule orders change exempt/zero-rated items only (S.I. 88 of 2026: exempt electricity supplies to $200 a month) (research bz.json, A)"
  | "5121 excises" =>
    .same "Excise on alcohol and tobacco unchanged for 2026: rows untouched since 1.6.2025 in the 2025-26 enactment list (research bz.json, A); fuel duties remain not modelled"
  | "2200 Social Security employer (Table 2)" =>
    .same "Social Security employer Schedule Table 3 (in force 4 Apr 2022 per the SSB; $2.60 a week at 65 and over): unchanged in 2025-26 (no Social Security instrument in 2025-26, research bz.json enactment list, A)"
  | "1200 Income tax (persons other than employed persons)" =>
    .same "Non-resident withholding (Cap. 55 s. 113, Sched. IX) unchanged: no amendment of Cap. 55 enacted 1.1.2025-17.10.2026 (research bz.json, A)"
  | "5200 Motor vehicle licence duty" =>
    .same "Complete list screen (reviewer R9): belize-law laws.csv lists Acts 2025 Nos. 1-25 and 2026 Nos. 1-23 and S.I. 2025 Nos. 1-162 and 2026 Nos. 1-98 with no numbering gap. (builder B12, B)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([BzGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Complete list screen (reviewer R9): belize-law laws.csv lists Acts 2025 Nos. 1-25 and 2026 Nos. 1-23 and S.I. 2025 Nos. 1-162 and 2026 Nos. 1-98 with no numbering gap. Tax texts among them: Act 1/2025 Social Security (Amendment) Act 2024 (in force 19.12.2024: NHI management, ss. (research B; builder B12: withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Income tax on employed persons (Cap. 55 as amended by Act 40 of 2024) and Social Security employee table unchanged: no Cap. 55 or Social Security amendment 1.1.2025-17.10.2026 (research bz.json enactment list, A)",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "Complete list screen (reviewer R9): belize-law laws.csv lists Acts 2025 Nos. 1-25 and 2026 Nos. 1-23 and S.I. 2025 Nos. 1-162 and 2026 Nos. 1-98 with no numbering gap. (builder B12)" }, { oecd := .estate, why := "Complete list screen (reviewer R9): belize-law laws.csv lists Acts 2025 Nos. 1-25 and 2026 Nos. 1-23 and S.I. 2025 Nos. 1-162 and 2026 Nos. 1-98 with no numbering gap. (builder B12)" }, { oecd := .wealth, why := "Complete list screen (reviewer R9): belize-law laws.csv lists Acts 2025 Nos. 1-25 and 2026 Nos. 1-23 and S.I. 2025 Nos. 1-162 and 2026 Nos. 1-98 with no numbering gap. (builder B12)" }],
    notes := ["BZ 2026: kernel 2.10.0 dated model; family statuses in BzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] }

def model : GlobalModel := BzGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((BzGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [BzGlobal.Capital.capF.name]

end BzGlobal.Y2026

namespace BzGlobal
open TaxKernel TaxKernel.Global

/-- BZ with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BzGlobal
