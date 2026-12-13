import StGlobal.Model
import TaxKernel.Global2

/-! # ST: 2026 year key
The 2025 rules are carried forward, 2026 unverified. Existing unsupported notes remain visible.
-/
namespace StGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := StGlobal.model
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    families := fun n => match n with
      | "1200 Imposto sobre o Rendimento das Pessoas Colectivas (IRC)" => .replace [StGlobal.corporate2026]
      | _ => .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    notes := ["ST: carried forward, 2026 unverified (Y26 y26b); IRC minimum from Lei 3/2026 (OGE 2026) art. 8(10) (reviewer O6)"],
    keepUnsupported := false,
    unsupported := fun _ g => StGlobal.consumptionNotes g ++ StGlobal.corporateNotes2026 g ++ StGlobal.socialNotes g }
def model : GlobalModel := baseline.forYear plan
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == 2026
#guard (baseline.families.filter plan.isUnknown).isEmpty
end StGlobal.Y2026

namespace StGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
end StGlobal
