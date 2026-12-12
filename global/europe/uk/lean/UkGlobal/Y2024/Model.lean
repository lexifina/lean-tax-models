import UkGlobal.Model
import UkGlobal.Y2024.Capital

/-!
# United Kingdom: tax year 2024 (= 2024-25, 6 April 2024 to 5 April 2025; kernel 2.10.0 `GlobalModel.forYear`) (QA fix 2026-11-22)

The 2025 key is the tax year from 6 April 2025; this key covers the tax year in force on 1 January 2025 (PLAN: every fiscal
year overlapping 1 Jan 2025 to 22 Nov 2026). PIT: the vendored 1.x model reads the household's year and carries the
2024-25 parameters (UkTax/Params.lean: the FA 2024 / F(No. 2)A 2024 values, its #guards): `.same`. CGT on disposals: Y2024/Capital.lean (builder 5, kernel 2.13.1: disposals dated in 2024-25). No other family was read for 2024-25: each is unknown (grade C, listed
"<tax>: 2024 not modelled (grade C)"). A line reaches this key with `"year": 2024` or a date in 2024.
-/

namespace UkGlobal.Y2024
open TaxKernel TaxKernel.Global

def plan : YearPlan :=
  { year := 2024,
    pit := .same "UkTax (vendored 1.x) 2024-25 parameters (UkTax/Params.lean), read by the 1.x model from the household year",
    notes := ["United Kingdom 2024 (= 2024-25): kernel 2.10.0 dated model (QA fix 2026-11-22); PIT from the 1.x 2024-25 parameters, every other family not read (grade C)"],
    families := fun n => if n == "1100 CGT on disposals" then .replace Y2024.Capital.families else .unknown,
    keepUnsupported := false,
    unsupported := fun args g => Y2024.Capital.unsupported args g }

def model : GlobalModel := UkGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == "2024"
-- builder 5 (reviewer 2026-11-22): CGT 2024-25 (Y2024/Capital.lean) is the one family read; every other is unknown
#guard (UkGlobal.model.families.filter (fun f => !plan.isUnknown f)).map (·.name) == ["1100 CGT on disposals"]

end UkGlobal.Y2024
