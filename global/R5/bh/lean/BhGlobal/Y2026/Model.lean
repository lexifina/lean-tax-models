import BhGlobal.Model
import BhGlobal.Y2026.Social
import BhGlobal.Y2026.Payroll

/-!
# Bahrain: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

4, PM Decision 79/2025, DL 44/2026, Law 19/2026; LLOC texts).

| 2025 family | 2026 |
|---|---|
| PIT (1.x, employee social insurance) | same: arts 17, 33(2), DL 78/2006 art. 6(1) unchanged |
| 2200 SIO employer | changed: old-age 15 % (Law 14/2022 art. 4) | `Y2026.Social` |
| 3000 LMRA | changed: BHD 7.5 / 12.5 a month, BHD 105 a year per permit (Decision 79/2025) | `Y2026.Payroll` |
| other families | unknown (incomplete) |
-/

namespace BhGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((BhGlobal.model.families.filter fun f => ["2200 SIO employer contributions", "3000 LMRA monthly fee"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Income tax (oil companies)", "Sale agreement registration fee", "ضريبة القيمة المضافة", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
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
  | "2200 SIO employer contributions" => .replace (([BhGlobal.Y2026.social26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Income tax (oil companies)", "Sale agreement registration fee", "ضريبة القيمة المضافة", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t) })
  | "3000 LMRA monthly fee" => .replace (([BhGlobal.Y2026.payroll26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Income tax (oil companies)", "Sale agreement registration fee", "ضريبة القيمة المضافة", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t) })
  | "1200 Income tax (Legislative Decree 22/1979)" =>
    .same "PwC Bahrain (Last reviewed 26.7.2026) taxes on corporate income: 46 % on net profits of oil and gas / hydrocarbon businesses"
  | "4400 property registration fee" =>
    .same "PwC Bahrain (Last reviewed 26.7.2026) corporate other taxes, Stamp duty: on the transfer and/or registration of real estate only, 2 %, reduced to 1.7 % when paid within two months of the transaction (= the 2025 model: 2 % with 15 % of the fee deducted within 60 days)."
  | "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية" =>
    .replace ((BhGlobal.model.families.filter (·.name == "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(([] : List String).any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if (["الضريبة الانتقائية"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: PwC Bahrain (Last reviewed 26.7.2026) corporate other taxes: current standard VAT rate 10 % (since 1.1.2022). (kept; the entry 7 charges of this family are listed incomplete)") } })
  | "5123 customs import duty (WTO IDB 2025)" => .replace ((BhGlobal.model.families.filter (·.name == "5123 customs import duty (WTO IDB 2025)")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Social Insurance Law DL 24/1976 art. 33(2) employee old-age 7 % and art. 17 ceiling BHD 4,000 a month, DL 78/2006 art. 6(1) unemployment 1 %: unchanged in 2026 (DL 44/2026 adds a minimum contribution wage only for persons first registered after it; Law 19/2026 amends art. 144; LLOC texts)",
    families := familyYear,
    absent := [],
    notes := ["Bahrain 2026: kernel 2.10.0 dated model; family statuses in BhGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => BhGlobal.socialUnsupported g ++ BhGlobal.Y2026.payrollUnsupported26 g ++ droppedNotes args g ++ ((((BhGlobal.model.families.filter (·.name == "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية")).flatMap fun f => f.run args g []).filter fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map fun t => s!"{t}: 2026 not modelled (incomplete)") }

def model : GlobalModel := BhGlobal.model.forYear plan

#guard (BhGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end BhGlobal.Y2026

namespace BhGlobal
open TaxKernel TaxKernel.Global

/-- Bahrain with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end BhGlobal
