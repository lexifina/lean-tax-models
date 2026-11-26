import PgGlobal.Model
import PgGlobal.Y2026.Corporate
import TaxKernel.Global2

/-!
# Papua New Guinea: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5111 Goods and Services Tax | same (research changed): 10 % unchanged; 13 essential goods zero-rated all of 2026 not separable: listed |
-/

namespace PgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((PgGlobal.model.families.filter fun f => ["5111 Goods and Services Tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on payments to non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Goods and Services Tax" => .replace ((PgGlobal.model.families.filter (·.name == "5111 Goods and Services Tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Withholding tax on payments to non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: 2026 Budget Vol. 1 s. 7.4: GST stays 10 % (GST Act 2003 s. 8); the GST (2026 Budget)(Amendment) Bill 2025 only widens the GST Monitoring System; 13 key household goods categories zero-rated since 1.6.2025, extended to 31.12.2026 (s. 1.3, s. 7.4 fn. 6): categories not listed, food line not separable: listed (zeroRatingNote), food charged 10 % (an upper bound)" } })
  | "1200 corporate income tax and withholding" =>
    .replace PgGlobal.Y2026.Corporate.families
  | "5121 Excise duty (petroleum) (F1)" => .replace [PgGlobal.F1Excise1.family26]
  | "1100 Withholding on resident individuals' dividends and interest (Y3)" => .replace [PgGlobal.Y3Income4.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PwC (23.9.2026) prints the resident scale under ITA 2025: 0 to 20,000 nil; 30 % to 33,000; 35 % to 70,000; 40 % to 250,000; 42 % above (tax 3,900 / 16,850 / 88,850 at the thresholds), the same as table1 of the 2025 model.",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ..." }, { oecd := .payroll, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ..." }, { oecd := .wealth, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ..." }, { oecd := .estate, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ..." }],
    notes := ["Papua New Guinea 2026: kernel 2.10.0 dated model; family statuses in PgGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => PgGlobal.Y3Income4.notes26 g ++ PgGlobal.F1Excise1.notes26 g ++ (PgGlobal.Consumption.unsupported args g).filter (fun t => !t.startsWith "excise (") ++ droppedNotes args g ++ (PgGlobal.Y2026.Corporate.unsupported26 g) }

def model : GlobalModel := PgGlobal.model.forYear plan

#guard (PgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end PgGlobal.Y2026

namespace PgGlobal
open TaxKernel TaxKernel.Global

/-- Papua New Guinea with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end PgGlobal
