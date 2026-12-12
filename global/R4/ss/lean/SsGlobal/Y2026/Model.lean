import SsGlobal.Model
import TaxKernel.Global2

/-! # SS: 2026 year key
The 2025 rules are carried forward, 2026 unverified. Existing unsupported notes remain visible.
-/
namespace SsGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := SsGlobal.model
def carriedVat26 : Family := R4.vatKnownToFamily SsGlobal.vatX "Financial Act 2024/2025 Schedule 1 (A) item 6; carried forward, 2026 unverified" "2027-01-01"
def carriedExcise26 : Family := exciseRuleFamily "Excise duty" (SsGlobal.accises.map fun e => { e.toRule with validFrom := "2026-01-01", validTo := "2027-01-01", statute := e.statute ++ "; carried forward, 2026 unverified" })
def carriedFamily (n : String) : FamilyYear :=
  if n == SsGlobal.vat.name then .replace [carriedVat26]
  else if n == SsGlobal.excise.name then .replace [carriedExcise26]
  else .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read"
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    families := carriedFamily,
    notes := ["SS: carried forward, 2026 unverified (Y26 y26b); the last read sales/excise rates apply throughout calendar 2026; the 2025 base charged only its first 181 days"],
    keepUnsupported := true }
def model : GlobalModel := baseline.forYear plan
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == "2026"
#guard (baseline.families.filter plan.isUnknown).isEmpty
end SsGlobal.Y2026

namespace SsGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
end SsGlobal
