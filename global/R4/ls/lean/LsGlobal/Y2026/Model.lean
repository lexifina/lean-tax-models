import LsGlobal.Model
import LsGlobal.Y2026.PitLine
import LsGlobal.Y2026.Consumption

/-!
# LS: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same: WTO IDB applied tariff notified for 2026 (HS 2022, member C426) read --year 2026 (cache customs/ |
| 5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2A) | changed: SACU common amounts from 25.2.2026 (Y2026/Consumption.lean) |
-/

namespace LsGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((LsGlobal.model.families.filter fun f => ["5123 customs import duties", "5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2A)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding on payments to non-residents", "Company income tax", "Value added tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2A)" => .replace (([LsGlobal.Y2026.excise26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Withholding on payments to non-residents", "Company income tax", "Value added tax"].any fun t => ch.tax.startsWith t) })
  | "5123 customs import duties" => .replace ((LsGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Withholding on payments to non-residents", "Company income tax", "Value added tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C426) read --year 2026 (cache customs/cache/idb/C426_2026, 112 requests) for the 22 HS6 of customs/packs/ls.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C426): 89 ..." } })
  | "5111 Value added tax" =>
    .same "Budget Speech 2026/27 (18.2.2026, read in full): revenue measures paras 31, 52-53, 70-71 name no change to the VAT rate (15 %) or its exemptions; only electronic VAT filing is expanded; the income tax, tax administration and VAT administration bills are only announced for 20 ..."
  | "1200 Company income tax" =>
    .same "Budget Speech 2026/27 (18.2.2026, read in full): revenue measures paras 31, 52-53, 70-71 name no change to the corporate income tax rate;; Budget Speech 2026/27 (18.2.2026, read in full): revenue measures paras 31, 52-53, 70-71 name no change to withholding tax rates; the income tax, tax admin ..."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "Budget Speech 2026/27 (18.2.2026, read in full): revenue measures paras 31, 52-53, 70-71 name no change to employer social security contributions (none levied in the 2025 mode ..." }],
    notes := ["LS 2026: kernel 2.10.0 dated model; family statuses in LsGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes) then ["5121 Lesotho 2026 excise: the SACU common amounts from 25.2.2026 (Namibia GN 111 of 2026); Lesotho's own Customs and Excise notice for 2026 not read"] else []) ++ droppedNotes args g }

def model : GlobalModel := LsGlobal.model.forYear plan

#guard (LsGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end LsGlobal.Y2026

namespace LsGlobal
open TaxKernel TaxKernel.Global

/-- LS with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end LsGlobal
