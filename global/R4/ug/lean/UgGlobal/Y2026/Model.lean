import UgGlobal.Model
import UgGlobal.Y2026.Pit
import UgGlobal.Y2026.Consumption
import UgGlobal.Y2027.Model
import UgGlobal.FamilyIds

/-!
# Uganda: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026 + 2027)

Research: `y2026/research/ug.json` (research F: URA FY 2026/27 booklet and notices via Internet Archive). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ug_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | key 2026 = year of income 2025/26: table unchanged (B) | `Y2026.Pit.k26` |
| 5121 excise | from 1.7.2026: spirits minimum 3,500, motor spirit 1,750, gas oil 1,430 (B); Jan-Jun 2026 and other goods C | `Y2026.Consumption` |
| VAT, CIT + non-resident WHT, dividend/interest WHT, stamp duties, customs | unchanged (B) | `.same` |
| NSSF | unknown | |
-/

namespace UgGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" =>
    .same "rate in force in 2025/26 and 2026/27: VAT Act Cap. 349 s. 24 18 %; the VAT (Amendment) Act 2026 only raises the registration threshold (UGX 150 m -> 300 m) and the EFRIS refund threshold, URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "1200 Income tax (companies)" =>
    .same "rate in force in 2025/26 and 2026/27: ITA Schedule 3 Part III para 1 30 % and Part IV 15 % non-resident WHT; the Income Tax (Amendment) Act 2026 changes neither (royalty definition, exemptions, new WHT items: 5 % on widely-issued debenture interest abroad not modelled), URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "1100 Withholding tax on dividends (resident)" =>
    .same "rate in force in 2025/26 and 2026/27: ITA Schedule 3 Part IX 15 % on resident dividends, not changed by the Income Tax (Amendment) Act 2026, URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "1100 Withholding tax on interest (resident)" =>
    .same "rate in force in 2025/26 and 2026/27: ITA Schedule 3 Part IX 15 % on resident interest, not changed by the Income Tax (Amendment) Act 2026, URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "4400 Stamp duty on transfers (land, buildings, unlisted shares)" =>
    .same "rate in force in 2025/26 and 2026/27: Stamp Duty Act Schedule 2 item 63: the Stamp Duty (Amendment) Act 2026 adds returns, penal tax and vehicle duties only, URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "4400 Stamp duty on transfers of listed shares traded on the stock exchange" =>
    .same "rate in force in 2025/26 and 2026/27: Stamp Duty Act Schedule 2 item 63 (b): untouched by the Stamp Duty (Amendment) Act 2026, URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "5123 customs import duties" =>
    .same "EAC CET as in the 2025 model: the FY 2026/27 customs measures are remissions and stays for named inputs (not modelled), URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "5121 Excise duty" => .replace UgGlobal.Y2026.exciseFamilies26
  | "2200 NSSF standard contribution (employer share)" =>
    .same "NSSF legal menu (Internet Archive 15.10.2026) lists no amendment after the NSSF (Amendment) Act 2022 (reviewer M5, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (UgGlobal.Y2026.Pit.k26.computeWith args c).toJson) UgGlobal.Y2026.Pit.evidence26,
    families := familyYear,
    absent := [],
    notes := ["Uganda 2026: kernel 2.10.0 dated model; family statuses in UgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => UgGlobal.Y2026.exciseNotes26 g }

def model : GlobalModel := UgGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (UgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard UgGlobal.model.families.all fun f => (f.name == "2200 NSSF standard contribution (employer share)") == (f.id == some UgGlobal.FamilyIds.fam2200NssfStandardContributionEmployerS)
#guard model.families.all fun f => (f.name == "2200 NSSF standard contribution (employer share)") == (f.id == some UgGlobal.FamilyIds.fam2200NssfStandardContributionEmployerS)
end UgGlobal.Y2026

namespace UgGlobal
open TaxKernel TaxKernel.Global

/-- Uganda with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model, Y2027.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026, 2027]

end UgGlobal
