import UgGlobal.Model
import UgGlobal.Y2026.Pit
import UgGlobal.Y2026.Consumption
import UgGlobal.Y2027.Model

/-!
# Uganda: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026 + 2027)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | key 2026 = year of income 2025/26: table unchanged | `Y2026.Pit.k26` |
| 5121 excise | from 1.7.2026: spirits minimum 3,500, motor spirit 1,750, gas oil 1,430 (B); Jan-Jun 2026 and other goods C | `Y2026.Consumption` |
| VAT, CIT + non-resident WHT, dividend/interest WHT, stamp duties, customs | unchanged | `.same` |
| NSSF | unknown | |
-/

namespace UgGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" =>
    .same "rate in force in 2025/26 and 2026/27: VAT Act Cap. 349 s. 24 18 %; the VAT (Amendment) Act 2026 only raises the registration threshold (UGX 150 m -> 300 m) and the EFRIS refund threshold, URA booklet 'Tax amendments FY 2026/27' and URA notices (copy of 2026-10-02/20261013; official secondary, Acts not read) (B)"
  | "1200 Income tax (companies)" =>
    .same "rate in force in 2025/26 and 2026/27: ITA Schedule 3 Part III para 1 30 % and Part IV 15 % non-resident WHT; the Income Tax (Amendment) Act 2026 changes neither (royalty definition, exemptions, new WHT items: 5 % on widely-issued debenture interest abroad not modelled), URA booklet 'Tax amendments FY 2026/27' and URA notices (copy of 2026-10-02/20261013; official secondary, Acts not read) (B)"
  | "1100 Withholding tax on dividends (resident)" =>
    .same "rate in force in 2025/26 and 2026/27: ITA Schedule 3 Part IX 15 % on resident dividends, not changed by the Income Tax (Amendment) Act 2026, URA booklet 'Tax amendments FY 2026/27' and URA notices (copy of 2026-10-02/20261013; official secondary, Acts not read) (B)"
  | "1100 Withholding tax on interest (resident)" =>
    .same "rate in force in 2025/26 and 2026/27: ITA Schedule 3 Part IX 15 % on resident interest, not changed by the Income Tax (Amendment) Act 2026, URA booklet 'Tax amendments FY 2026/27' and URA notices (copy of 2026-10-02/20261013; official secondary, Acts not read) (B)"
  | "4400 Stamp duty on transfers (land, buildings, unlisted shares)" =>
    .same "rate in force in 2025/26 and 2026/27: Stamp Duty Act Schedule 2 item 63: the Stamp Duty (Amendment) Act 2026 adds returns, penal tax and vehicle duties only, URA booklet 'Tax amendments FY 2026/27' and URA notices (copy of 2026-10-02/20261013; official secondary, Acts not read) (B)"
  | "4400 Stamp duty on transfers of listed shares traded on the stock exchange" =>
    .same "rate in force in 2025/26 and 2026/27: Stamp Duty Act Schedule 2 item 63 (b): untouched by the Stamp Duty (Amendment) Act 2026, URA booklet 'Tax amendments FY 2026/27' and URA notices (copy of 2026-10-02/20261013; official secondary, Acts not read) (B)"
  | "5123 customs import duties" =>
    .same "EAC CET as in the 2025 model: the FY 2026/27 customs measures are remissions and stays for named inputs (not modelled), URA booklet 'Tax amendments FY 2026/27' and URA notices (copy of 2026-10-02/20261013; official secondary, Acts not read) (B)"
  | "5121 Excise duty" => .replace UgGlobal.Y2026.exciseFamilies26
  | "2200 NSSF standard contribution (employer share)" =>
    .same "NSSF legal menu (copy of 15.10.2026) lists no amendment after the NSSF (Amendment) Act 2022"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (UgGlobal.Y2026.Pit.k26.computeWith args c).toJson) UgGlobal.Y2026.Pit.evidence26,
    families := familyYear,
    absent := [],
    notes := ["Uganda 2026: kernel 2.10.0 dated model; family statuses in UgGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => UgGlobal.Y2026.exciseNotes26 g }

def model : GlobalModel := UgGlobal.model.forYear plan

#guard (UgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end UgGlobal.Y2026

namespace UgGlobal
open TaxKernel TaxKernel.Global

/-- Uganda with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model, Y2027.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026, 2027]

end UgGlobal
