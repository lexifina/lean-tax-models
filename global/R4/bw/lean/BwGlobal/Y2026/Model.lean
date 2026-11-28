import BwGlobal.Model
import BwGlobal.Y2026.Capital
import BwGlobal.Y2026.Corporate

/-!
# Botswana: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (ITA 2026 Sched. 1 paras 1-2) |
| 5111 VAT | unchanged (14 %) |
| 1100 dividend WHT | 10 % in both years, under Act 6/2021 s. 4(b) and Act 13/2026 Schedule 1 | `Y2026.Capital` |
| 1200 company tax | changed: 22 % kept for calendar-2026 accounts (ss. 45 (7), 144 (a)); non-resident dividend WHT 10 % from 2026-07-01 | `Y2026.Corporate` |
| transfer duty, customs | unknown |
-/

namespace BwGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" =>
    .same "Value Added Tax Act, 2026 (No. 15 of 2026, Extraordinary Gazette 1 July 2026) replaces the VAT Act and keeps the standard rate 14 %"
  | "1100 Withholding tax on dividends received by residents (10 %, final)" => .replace BwGlobal.Y2026.capitalFamilies26
  | "1200 Company tax" => .replace BwGlobal.Y2026.corporateFamilies26
  | "5123 customs import duties" =>
    .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C072) read --year 2026 (cache customs/cache/idb/C072_2026, 112 requests) for the 22 HS6 of customs/packs/bw.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C072): 89 ..."
  | "4400 Transfer duty on acquisitions of immovable property by citizens (5 % of the value above P1 500 000)" =>
    .same "PwC Botswana individual other taxes (Last reviewed 9.1.2026): transfer duty payable by the purchaser, Botswana citizens 5 % of the property value with the first BWP 1.5 million exempt (as modelled; Transfer Duty (Amendment) Act 2023)."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Income Tax Act, 2026 Sched. 1 para 1 (resident individuals 0 to 48 000; 5 / 12.5 / 18.75 / 25 % ; 27.5 % above 400 000) and para 2 equal the 1.x sched and gainSched",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "PwC Botswana individual and corporate other taxes (Last reviewed 9.1.2026): there are no social security taxes or contributions in Botswana (not levied in 2026, as in 2025)." }],
    notes := ["Botswana 2026: kernel 2.10.0 dated model; family statuses in BwGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] }

def model : GlobalModel := BwGlobal.model.forYear plan

#guard (BwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end BwGlobal.Y2026

namespace BwGlobal
open TaxKernel TaxKernel.Global

/-- Botswana with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end BwGlobal
