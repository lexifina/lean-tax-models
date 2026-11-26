import EgGlobal.Model
import EgGlobal.Y2026.Property
import EgGlobal.Y2026.Pit
import EgGlobal.Y2026.Consumption
import EgGlobal.Y2026.Social

/-!
# Egypt: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: SI contribution wage 2,700-16,700 (NOSI notice); arts. 7-8 unchanged | `Y2026.Pit` |
| 5111 VAT, 5121 table tax | changed: cigarette limits 60.21 / 86.55 from 5/11/2026; VAT 14 %, soft drinks 8 % kept | `Y2026.Consumption` |
| 1200 corporate | unchanged |
| 2200 employer | changed: contribution wage up to 16,700 a month | `Y2026.Social` |
| 4100 property | unknown |
-/

namespace EgGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 الضريبة على أرباح الأشخاص الاعتبارية" =>
    .same "Income Tax Law 91/2005 art. 49 (22.5 %) not touched by Law 151/2026; Law 150/2026 (procedures) not read; no other 2026 income tax law on ETA's list (B)"
  | "5111 الضريبة على القيمة المضافة, 5121 ضريبة الجدول" => .replace EgGlobal.Y2026.consumptionFamilies26
  | "2200 social insurance (employer)" => .replace EgGlobal.Y2026.socialFamilies26
  | "4100 الضريبة على العقارات المبنية" =>
    .replace EgGlobal.Y2026.Property.families
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Egypt 2026: kernel 2.10.0 dated model; family statuses in EgGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ (EgGlobal.Y2026.Property.notes26 g) ++ EgGlobal.Y2026.socialNotes26 g }

def model : GlobalModel := EgGlobal.model.forYear plan

#guard (EgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end EgGlobal.Y2026

namespace EgGlobal
open TaxKernel TaxKernel.Global

/-- Egypt with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end EgGlobal
