import LyGlobal.Model
import TaxKernel.Global2
import LyGlobal.Y2026.Pit
import LyGlobal.Y2026.Corporate

/-!
# Libya: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x out copied) | Law 7/2010 ordinary tax retained; Law 44/1970 amount uncomputed because the reported 2025 cancellation and 2026 status lack a read primary instrument |
| 1200 company income tax and Law 44/1970 | basic company income tax retained; Law 44 amount uncomputed pending primary 2025 cancellation and 2026 status |
| 4400 stamp duty on real-property transfers | unknown (incomplete): not read for 2026 |
-/

namespace LyGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((LyGlobal.model.families.filter fun f => ["1200 ضريبة الدخل على الشركات وضريبة الجهاد"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 social security (employer)" =>
    .same "Social Security Fund contribution table (ssf.gov.ly/?page_id=654, read 26.11.2026): 'من 1991/06/01 م الى الآن' (from 1 June 1991 until now); national employer 10.500 % of salary, non-national employer 11.250 % when input lyEmployerForeign = true (Fund decision 182/1991 art. 1(b)-(c), effective for wage contributions under art. 2; owner 26.11.2026)"
  | "1200 ضريبة الدخل على الشركات وضريبة الجهاد" => .replace (([LyGlobal.Y2026.corporate26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(([] : List String).any fun t => ch.tax.startsWith t) })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (LyGlobal.Y2026.Pit.k26.computeWith args c).toJson) LyGlobal.Y2026.Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Libya 2026: kernel 2.10.0 dated model; family statuses in LyGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => LyGlobal.Y2026.unsupported26 g ++ droppedNotes args g }

def model : GlobalModel := LyGlobal.model.forYear plan

#guard (LyGlobal.model.families.filter plan.isUnknown).map (·.name) == ["4400 ضريبة الدمغة (التصرفات العقارية)"]
#guard model.year == "2026"

end LyGlobal.Y2026

namespace LyGlobal
open TaxKernel TaxKernel.Global

/-- Libya with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end LyGlobal
