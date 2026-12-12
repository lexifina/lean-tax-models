import UgGlobal.Model
import UgGlobal.Y2026.Pit

/-!
# Uganda: tax year 2027 (kernel 2.10.0 `GlobalModel.forYear`)

Research: `y2026/research/ug.json` (key 2027 = year of income 2026/27, PLAN.md fiscal-year rule). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ug27_cfg.json`.

| 2025 family | 2027 |
|---|---|
| PIT (1.x) | key 2027 = year of income 2026/27: Schedule 4 Part I replaced from 1.7.2026 (B) | `Y2026.Pit.k27` |
| CIT + non-resident WHT, dividend/interest WHT | unchanged (B) | `.same` |
| event taxes (events in 2027, after 22.11.2026), NSSF | unknown | |
| 5123 customs | unchanged (B): FY 2026/27 measures are remissions/stays for named inputs (URA booklet, research F) | |
-/

namespace UgGlobal.Y2027
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax (companies)" =>
    .same "year of income 2026/27: ITA Schedule 3 Part III para 1 30 % and Part IV 15 % non-resident WHT; the Income Tax (Amendment) Act 2026 changes neither (royalty definition, exemptions, new WHT items: 5 % on widely-issued debenture interest abroad not modelled), URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "1100 Withholding tax on dividends (resident)" =>
    .same "year of income 2026/27: ITA Schedule 3 Part IX 15 % on resident dividends, not changed by the Income Tax (Amendment) Act 2026, URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "1100 Withholding tax on interest (resident)" =>
    .same "year of income 2026/27: ITA Schedule 3 Part IX 15 % on resident interest, not changed by the Income Tax (Amendment) Act 2026, URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | "5123 customs import duties" =>
    .same "year of income 2026/27: EAC CET as in the 2025 model: the FY 2026/27 customs measures are remissions and stays for named inputs (not modelled), URA booklet 'Tax amendments FY 2026/27' and URA notices (Internet Archive 20261002/20261013; official secondary, Acts not read; research F) (B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2027,
    pit := .line (fun args c => (UgGlobal.Y2026.Pit.k27.computeWith args c).toJson) UgGlobal.Y2026.Pit.evidence27,
    families := familyYear,
    absent := [],
    notes := ["Uganda 2027: kernel 2.10.0 dated model; family statuses in UgGlobal/Y2027/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] }

def model : GlobalModel := UgGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (UgGlobal.model.families.filter plan.isUnknown).map (·.name) == ["5111 Value Added Tax", "5121 Excise duty", "2200 NSSF standard contribution (employer share)", "4400 Stamp duty on transfers (land, buildings, unlisted shares)", "4400 Stamp duty on transfers of listed shares traded on the stock exchange"]
#guard model.year == "2027"

end UgGlobal.Y2027
