import TaxKernel.Global2
import PsGlobal.Model

/-!
# PS: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5111 ضريبة القيمة المضافة | same: PwC Palestinian territories (Last reviewed 12.8.2026; corporate significant developments: none in the past year) corpora |
-/

namespace PsGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((PsGlobal.model.families.filter fun f => ["5111 ضريبة القيمة المضافة"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["ضريبة الدخل على الشخص المعنوي", "ضريبة الأبنية", "ضريبة الأراضي"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 ضريبة القيمة المضافة" => .replace ((PsGlobal.model.families.filter (·.name == "5111 ضريبة القيمة المضافة")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["ضريبة الدخل على الشخص المعنوي", "ضريبة الأبنية", "ضريبة الأراضي"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: PwC Palestinian territories (Last reviewed 12.8.2026; corporate significant developments: none in the past year) corporate other taxes: VAT rate 16 % (also on imports)." } })
  | "1200 ضريبة الدخل (الشخص المعنوي)" =>
    .replace ((PsGlobal.model.families.filter (·.name == "1200 ضريبة الدخل (الشخص المعنوي)")).map fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "خصم الضريبة من المصدر" then "; 2026: carried forward, 2026 unverified (Y26 y26b)" else "") ++ "; 2026: PwC Palestinian territories (last reviewed 12.8.2026; corporate significant developments: none in the past year): 15 % on legal entities, 20 % for telecom companies and companies under a franchise or monopoly, as modelled (B)" } })
  | "1100 Income tax on gains (F2)" => .same "Deloitte Palestinian Territories Highlights 2025 and 2026 (both updated January), individual taxation, same wording: gains of individuals are taxed at the regular PIT rates (5/10/15 % after the NIS 36,000 standard deduction, as the PIT model), but gains from the sale of investments not held for trading (shares, bonds, real property held as investment) are exempt. A household disposal of investment assets therefore bears no tax in either year; gains on trading assets join the PIT base."
  | "4100 ضريبة الأبنية والأراضي" => .replace ((PsGlobal.model.families.filter (·.name == "4100 ضريبة الأبنية والأراضي")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PwC Palestinian territories (Last reviewed 12.8.2026; corporate significant developments: none in the past year) individual taxes on personal income: 5 % to ILS 75,000, 10 % to ILS 150,000, 15 % above; deductions: ILS 36,000 a year for being a resident; dividends from residents exempt: equal to the 2025 model (sched, exemption).",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "PwC Palestinian territories (Last reviewed 12.8.2026; corporate significant developments: none in the past year) corporate other taxes: There are no social security contributions in Palestine (DL ..." }],
    notes := ["PS 2026: kernel 2.10.0 dated model; family statuses in PsGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => PsGlobal.F2Gains0.notes26 g ++ [] ++ droppedNotes args g }

def model : GlobalModel := PsGlobal.model.forYear plan

#guard (PsGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end PsGlobal.Y2026

namespace PsGlobal
open TaxKernel TaxKernel.Global

/-- PS with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end PsGlobal
