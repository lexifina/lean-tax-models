import IrGlobal.Model
import IrGlobal.Cover
import TaxKernel.Global2
import IrGlobal.Y2026.Vat26

/-! # IR: 2026 year key
The 2025 rules are carried forward, 2026 unverified. Existing unsupported notes remain visible.
-/
namespace IrGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := IrGlobal.Cover.model
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    families := fun n => if n == "5111 VAT" then .replace [IrGlobal.Y2026.Vat26.family] else .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    notes := ["IR: carried forward, 2026 unverified (Y26 y26b)"],
    -- rc 1 Dec 2026: VAT 10 % on household purchases with the art. 9 exemptions (Y2026/Vat26.lean)
    keepUnsupported := false,
    unsupported := fun args g => (baseline.unsupported args g).filter (· != "IR VAT outside the 1404 standard clothing basket not modelled") ++ IrGlobal.Y2026.Vat26.notes g }
def model : GlobalModel := baseline.forYear plan
#guard model.year == "2026"
#guard (baseline.families.filter plan.isUnknown).map (·.name) == []
end IrGlobal.Y2026

namespace IrGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
#guard modelledYears dated.forYear == [2025, 2026]
end IrGlobal
