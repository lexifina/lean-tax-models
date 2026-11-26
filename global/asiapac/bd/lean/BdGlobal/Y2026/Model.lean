import BdGlobal.Model
import BdGlobal.Y2026.Pit

/-!
# Bangladesh: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

96 of 2026).

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: income year 2026-27, s. 78 rebate 10 % / Tk 7.50 lakh (FA 2026 s. 61) | `Y2026.Pit` |
| 1200 corporate | company rates kept, non-resident withholding C |
| other families | unknown |
-/

namespace BdGlobal.Y2026
open TaxKernel TaxKernel.Global


def carryRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def carryInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := carryRaw g.raw, household := { g.household with year := 2025, raw := carryRaw g.household.raw } }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "FA 2026 Schedule 2 para (ঘ) (tax years 2026-27 to 2030-31) keeps the company rates the 2025 model applies (A); non-resident deduction sections not among those FA 2026 amends (Finance Act 2026 (Act 96 of 2026, gazette 30.6.2026; Bengali OCR): its section headers list every ITA 2023 section it amends; B)"
  | "4400 tax on stock-exchange transactions (ITA 2023 s. 137)" =>
    .same "ITA 2023 s. 137 not among the sections FA 2026 amends; Finance Act 2026 (Act 96 of 2026, gazette 30.6.2026; Bengali OCR): its section headers list every ITA 2023 section it amends"
  | "4400 transfer duties on property" =>
    .same "stamp duty on conveyances not amended by FA 2026; Finance Act 2026 (Act 96 of 2026, gazette 30.6.2026; Bengali OCR): its section headers list every ITA 2023 section it amends"
  | "5111 VAT and 5112 turnover tax" => .replace (BdGlobal.Consumption.families.map fun f =>
      { f with run := fun a g p => (f.run a (carryInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; 2025 calendar input retained" } })
  | "5123 customs import duty (WTO IDB 2025)" => .same "carried forward, 2026 unverified; 2025 customs schedule retained pending primary2026 schedule"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Not levied: FA 2026 creates no payroll tax; Finance Act 2026 (Act 96 of 2026, gazette 30.6.2026; Bengali OCR): its section headers list every ITA 2023 section it amends" }],
    notes := ["Bangladesh 2026: kernel 2.10.0 dated model; family statuses in BdGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] }

def model : GlobalModel := BdGlobal.model.forYear plan

#guard (BdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end BdGlobal.Y2026

namespace BdGlobal
open TaxKernel TaxKernel.Global

/-- Bangladesh with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end BdGlobal
