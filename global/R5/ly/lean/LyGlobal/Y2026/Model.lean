import LyGlobal.Model
import TaxKernel.Global2
import LyGlobal.Y2026.Pit
import LyGlobal.Y2026.Corporate

/-!
# Libya: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x out copied) | changed: Law 7/2010 arts. 36, 58 as built, no Jihad tax (cancelled from 14.7.2025) (Y2026/Pit.lean; ly pit, errata correction) |
| 1200 income tax on companies and Jihad tax | changed: CIT 20 % (art. 70 not amended), Jihad tax not levied (Y2026/Corporate.lean) |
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
  | "1200 ضريبة الدخل على الشركات وضريبة الجهاد" => .replace (([LyGlobal.Y2026.corporate26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(([] : List String).any fun t => ch.tax.startsWith t) })
  | "2200 social security (employer)" =>
    .same "Social Security Fund contribution table (ssf.gov.ly/?page_id=654, read 26.11.2026): the shares of 1.6.1991 apply 'until now' (employer 10.500 %); no 2026 instrument changing them is shown there (f35)"
  | "4400 ضريبة الدمغة (التصرفات العقارية)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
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

#guard (LyGlobal.model.families.filter plan.isUnknown).map (·.name) == []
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
