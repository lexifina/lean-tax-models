import SgGlobal.Model
import SgGlobal.Y2026.PitLine
import SgGlobal.Y2026.Consumption

/-!
# Singapore: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: CPF OW ceiling $8,000, 55-60 18 %, 60-65 12.5 % (copy SgTax26); schedule unchanged | `Y2026.PitLine` |
| every other family | unknown (research unknown) |
| 1200 CIT 17 % | unchanged; non-resident WHT filtered out (C) |
| 5111 GST 9 %, 5121 excise | GST unchanged; road tax kept (sgRoad26); excise changed B (sg 1: tobacco +20 % from 12.2.2026; `Y2026.Consumption`) |
| 4100 property tax, 4400 BSD/ABSD | unchanged |
-/

namespace SgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SgGlobal.model.families.filter fun f => ["1200 corporate income tax and withholding"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Excise duty"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

def sgWht26 : String := "IRAS withholding-tax page (18.11.2025) rates for non-residents as for 2025, no 2026 change found"
def sgRoad26 : String := "LTA road-tax page of 30.10.2026: car and EV road-tax bands as for 2025"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4100 recurrent taxes on immovable property" =>
    .same "IRAS property tax rates page (Nov 2026): non-residential 10 % of annual value (official secondary: B)"
  | "4400 buyer's stamp duty" =>
    .same "IRAS BSD page (Nov 2026): residential bands 1-6 % from 15 Feb 2023, no later change; ABSD profile rates of 27 Apr 2023 (official secondary: B)"
  | "1200 corporate income tax and withholding" => .replace ((SgGlobal.model.families.filter (·.name == "1200 corporate income tax and withholding")).map fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ if ch.tax.startsWith "Withholding" then "; 2026: " ++ sgWht26 else "; 2026: Income Tax Act 1947 s. 43 (1) flat 17 % per IRAS CIT page (Nov 2026; official secondary: B); no YA 2027 rebate on the page (the YA 2025/2026 rebates are not modelled, as in 2025)" } })
  | "5111 GST; 5121 excise duties" => .replace ((SgGlobal.model.families.filter (·.name == "5111 GST; 5121 excise duties")).map fun f =>
      { f with run := fun a g p => (((f.run a g p).filter fun ch => !(["Excise duty"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ if ch.tax.startsWith "Road tax" then "; 2026: " ++ sgRoad26 else "; 2026: GST 9 % (IRAS 'Prevailing GST rate', Nov 2026: the rate since 1 Jan 2024; official secondary: B)" }) ++ SgGlobal.Y2026.excise26 g })
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on all 155 pack lines (research errata 2026-11-22, B; the 2025 tariff rules reused for 2026 events)"
  | "2200 CPF employer contribution" =>
    .same "CPF Act1953 FirstSchedule; employer charge computed by the 2026 PIT adapter using CPFBoardTable1 from1Jan2026, https://www.cpf.gov.sg/content/dam/web/employer/employer-obligations/documents/CPFcontributionratesfrom1Jan2026.pdf"
  | "3000 skills development levy" =>
    .same "Skills Development Levy Act version as at 6.1.2026 unchanged"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (SgGlobal.Y2026.k26.computeWith args c).toJson) SgGlobal.Y2026.evidence,
    families := familyYear,
    absent := [{ oecd := .estate, why := "PwC Worldwide Tax Summaries singapore, last reviewed 2 July 2026 (research/src/sg/r14/pwc_*.html), individual other taxes: \"Estate duty has been abolished for deaths occurring on or after 15 Febru ..." }, { oecd := .wealth, why := "PwC Worldwide Tax Summaries singapore, last reviewed 2 July 2026 (research/src/sg/r14/pwc_*.html), individual other taxes: \"There are no net wealth or net worth taxes in Singapore.\"." }],
    notes := ["Singapore 2026: kernel 2.10.0 dated model; family statuses in SgGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := SgGlobal.model.forYear plan

#guard (SgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end SgGlobal.Y2026

namespace SgGlobal
open TaxKernel TaxKernel.Global

/-- Singapore with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end SgGlobal
