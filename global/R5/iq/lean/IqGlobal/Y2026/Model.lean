import IqGlobal.Model
import TaxKernel.Global2

/-!
# Iraq: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | same: ITL 113/1982 arts. 12, 13 (iq pit) |
| sales tax, income tax (companies), social security, real estate, transfer | unknown (incomplete): 2026 not read (iq 2 open) |
-/

namespace IqGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((IqGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["ضريبة الاستقطاع", "ضريبة الدخل (الشركات)", "ضريبة العقار", "ضريبة نقل ملكية العقار (المالك الناقل)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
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
  | "4100 ضريبة العقار" =>
    .same "PwC Iraq (Last reviewed 24.6.2026; corporate significant developments: none in the past year) property taxes: basic tax of 10 % on the annual revenue of all real estate, collected from the owner or long-term lessee, the annual revenue discounted by 10 % for expenses and maintenance (= Law 162/19 ..."
  | "2200 social security (employer)" =>
    .same "PwC Iraq (Last reviewed 24.6.2026; corporate significant developments: none in the past year) individual and corporate other taxes: employer contribution 12 % (prime-category employers 25 %), employee 5 %, as modelled (Law 18/2023 art. 14)."
  | "1200 ضريبة الدخل" =>
    .same "PwC Iraq (corporate pages last reviewed 24.6.2026): significant developments none in the past year; company income tax 15 % as in 2025 (iq 6, secondary). The family's withholding charges (ITL 113/1982 arts. 2 (2), 19 (1) (a), 21 (5)) belong to entry 1, the same law and family, and carry its evidence (hand tie)"
  | "1100 Capital income and gains of individuals (detail) (F3)" => .replace [IqGlobal.F3Stack0.family26 (GlobalModel.ofCountry IqTax.country)]
  | "5126 ضريبة المبيعات" =>
    .same "PwC Iraq (Last reviewed 24.6.2026; corporate significant developments: none in the past year) other taxes: services of deluxe and first-class restaurants and hotels bear 10 % sales tax (as modelled) (tied by hand: heading 5126 and the RCC decision 36/1997 statute of entry 6 read)"
  | "4400 ضريبة نقل ملكية العقار" => .replace ((IqGlobal.model.families.filter (·.name == "4400 ضريبة نقل ملكية العقار")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Income Tax Law 113/1982 art. 12 allowances and art. 13 (1) scale (3/5/10/15 % at 250 000 / 500 000 / 1 000 000 IQD) as in the 1.x model: the GCT consolidated ITL page served 23.11.2026 (last edited 11.6.2023); art. 13 bis (4) routes changes through the budget law and no 2026 budget law was enacted (1/12 rule; Shafaq, secondary); GCT circulars list (26.7.2026) and PwC (13.1.2026): no 2026 change (iq pit, B)",
    families := familyYear,
    absent := [],
    notes := ["Iraq 2026: kernel 2.10.0 dated model; family statuses in IqGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => IqGlobal.F3Stack0.notes26 (GlobalModel.ofCountry IqTax.country) args g ++ [] ++ droppedNotes args g }

def model : GlobalModel := IqGlobal.model.forYear plan

#guard (IqGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end IqGlobal.Y2026

namespace IqGlobal
open TaxKernel TaxKernel.Global

/-- Iraq with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end IqGlobal
