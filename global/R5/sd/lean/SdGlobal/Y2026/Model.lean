import SdGlobal.Model
import SdGlobal.CxeConcepts
import SdGlobal.HouseholdConcepts
import TaxKernel.Global2

/-! # SD: 2026 year key
The 2025 rules are carried forward, 2026 unverified. Existing unsupported notes remain visible.
-/
namespace SdGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := (SdGlobal.HouseholdConcepts.model (SdGlobal.CxeConcepts.wrapM SdGlobal.model))
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    families := fun _ => .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    notes := ["SD: carried forward, 2026 unverified (Y26 y26b)"],
    keepUnsupported := true }
def model : GlobalModel := baseline.forYear plan
#guard model.year == "2026"
#guard (baseline.families.filter plan.isUnknown).isEmpty
end SdGlobal.Y2026

namespace SdGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
#guard modelledYears dated.forYear == [2025, 2026]
end SdGlobal
