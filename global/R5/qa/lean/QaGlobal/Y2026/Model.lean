import QaGlobal.Model
import TaxKernel.Global2.MultiYear
import QaGlobal.Y2026.Consumption

/-!
# Qatar: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (GRSIA) |
| 5121 excise | changed from 2026-07-07: Law 2/2026 schedules | `Y2026.Consumption` |
| 1200 income tax + WHT, 2200 GRSIA, 3000 work permits | unchanged |
| customs | unknown |
-/

namespace QaGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 الضريبة على الدخل" =>
    .same "Income Tax Law 24/2018 art. 8 (10 %) and art. 21 (WHT 5 %): no amending law in 2025-26 (MoJ API list of all 2025-26 records); CoM 4/2026 amends the executive regulations only (not read)"
  | "2200 GRSIA employer contribution" =>
    .same "Social Insurance Law 1/2022 art. 11 (employer 14 %, ceiling QAR 100 000 a month): no amending law in 2025-26 (MoJ API list of all 2025-26 records)"
  | "3000 work-permit fee" =>
    .same "MoL Decision 32/2025 (in force since 2025-09) is the current work-permit fee decision; no later decision in the 2026 records"
  | "5121 الضريبة الانتقائية" => .replace QaGlobal.Y2026.consumptionFamilies26
  | "5123 customs import duty (WTO IDB 2025)" => .replace ((QaGlobal.model.families.filter (·.name == "5123 customs import duty (WTO IDB 2025)")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "No PIT; GRSIA Law 1/2022 art. 11 (7 % insured share, QAR 100 000 ceiling): no amending law in 2025-26 (MoJ API list)",
    families := familyYear,
    absent := [] ++ [{ oecd := .transactions, why := "4400: not levied in 2025 and 2026: Not levied in 2025 and 2026: Deloitte Qatar Highlights 2025 and 2026 (identical wording): \"Transfer tax: There is no transfer tax. Stamp duty: There is no stamp duty. Real property tax: There is no real property tax.\"; PwC Qatar 17.9.2026 agrees. Only registration fees (MoJ Decisions 70/2025 and 72/2025, fee schedule not read) are charged, which are fees, not a tax." }],
    notes := ["Qatar 2026: kernel 2.10.0 dated model; family statuses in QaGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => QaGlobal.article4Value2026Notes g }

def model : GlobalModel := QaGlobal.model.forYear plan

#guard (QaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end QaGlobal.Y2026

namespace QaGlobal
open TaxKernel TaxKernel.Global

/-- Qatar with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end QaGlobal
