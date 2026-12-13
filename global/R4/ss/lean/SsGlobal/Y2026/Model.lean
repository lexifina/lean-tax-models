import SsGlobal.Model
import TaxKernel.Global2
import SsGlobal.FamilyIds

/-! # SS: 2026 year key
The 2025 rules are carried forward, 2026 unverified. Existing unsupported notes remain visible.
-/
namespace SsGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := SsGlobal.model
def carriedVat26 : Family := R4.vatKnownToFamily SsGlobal.vatX "Financial Act 2024/2025 Schedule 1 (A) item 6; carried forward, 2026 unverified" "2027-01-01"
def carriedExcise26 : Family := Family.withFamilyId ( exciseRuleFamily "Excise duty" (SsGlobal.accises.map fun e => { e.toRule with validFrom := (some (TaxKernel.Global.CalDay.ymd 2026 1 1)), validTo := (some (TaxKernel.Global.CalDay.ymd 2027 1 1)), statute := e.statute ++ "; carried forward, 2026 unverified" })) SsGlobal.FamilyIds.fam5121ExciseDuty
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
#guard model.year == 2026
#guard (baseline.families.filter plan.isUnknown).isEmpty
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard baseline.families.all fun f => (f.name == "5121 Excise duty") == (f.id == some SsGlobal.FamilyIds.fam5121ExciseDuty)
#guard model.families.all fun f => (f.name == "5121 Excise duty") == (f.id == some SsGlobal.FamilyIds.fam5121ExciseDuty)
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
