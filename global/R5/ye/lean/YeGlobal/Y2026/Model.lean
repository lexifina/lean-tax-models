import YeGlobal.Model
import TaxKernel.Global2

/-!
# Yemen: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ye.json` (reviewer R22, NEEDS25: Deloitte Yemen Highlights 2025 and 2026, both updated January); key created by reviewer F3 (build/bF3/ye_cfg.json). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ye_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (grade C): the 2026 income tax law texts were not read |
| every 2025 family | none in the 2025 model (the 2026 families are added by famgen runs) |
-/

namespace YeGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4100 ضريبة العقارات (Real property tax) (reviewer F3)" => .same "NEEDS25 (reviewer R22): Deloitte Yemen Highlights 2025 and 2026 (both updated January), Other taxes, same wording: an annual real property tax equal to one month's rent is imposed on the rental value of real property, i.e. one twelfth of the annual rental value. (reviewer F3)"
  | "4400 Transfer and registration taxes on immovable property (reviewer F3)" => .same "NEEDS25 (reviewer R22): Deloitte Yemen Highlights 2025 and 2026 (both updated January), Other taxes, same wording: there is no transfer tax and no stamp duty; a 1 % tax is imposed on the income from the sale of land, constructed property and land prepared for construction (read as 1 % of the sale price, paid by the seller). (reviewer F3)"
  | "1200 ضريبة الأرباح التجارية والصناعية (legal persons) (reviewer F3)" => .replace [YeGlobal.F3Company1.family26]
  | "6000 Zakat (Law 2/1999) (reviewer F3)" => .replace [YeGlobal.F3Company7.family26]
  | "5111 General sales tax (Law 19/2001) (reviewer G2)" => .replace [YeGlobal.G2Vat6.family26]
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 income tax and employee contributions are applied on the 2026 key; no 2026 source was read",
    families := familyYear,
    absent := [],
    notes := ["Yemen 2026: kernel 2.10.0 dated model; family statuses in YeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => YeGlobal.G2Vat6.notes26 g ++ YeGlobal.F3Company7.notes26 g ++ YeGlobal.F3Company1.notes26 g ++ YeGlobal.F3Property5.notes26 g ++ YeGlobal.F3Property4.notes26 g ++ [] }

def model : GlobalModel := YeGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (YeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end YeGlobal.Y2026

namespace YeGlobal
open TaxKernel TaxKernel.Global

/-- Yemen with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end YeGlobal
