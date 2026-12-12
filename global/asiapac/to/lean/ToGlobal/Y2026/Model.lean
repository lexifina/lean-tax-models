import ToGlobal.Model

/-!
# Tonga: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/c2025/to.json` entry 1 (research K). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/to_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | same (B): no 2025-2026 amendment to Income Tax Act or NRBF Act |
| 2200 employer social contributions | added (`ToGlobal.Social.family26`): NRBF Act (Cap. 8.08) ss. 2, 19-21, Second Schedule (employer 7.5 %) |
| 5121 Excise tax | same (B): no 2025-2026 excise order in the ago.gov.to captures (research K) |
| 1200 corporate income tax and withholding | same (B) |
| 5111 Consumption Tax | same (B) |
-/

namespace ToGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((ToGlobal.model.families.filter fun f => ["5121 Excise tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on payments to non-residents", "Income tax on companies", "Consumption Tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise tax" => .replace ((ToGlobal.model.families.filter (·.name == "5121 Excise tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Withholding tax on payments to non-residents", "Income tax on companies", "Consumption Tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: no excise order among the ago.gov.to 2025-2026 captures (research K to 1, B; currency after 2022 not proven): tobacco TOP 750/580 per kg, fuel 75 seniti per litre" } })
  | "1200 corporate income tax and withholding" =>
    .same "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund o ...; Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund o ... (builder B13, B)"
  | "5111 Consumption Tax" =>
    .same "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (research B; builder B13)",
    families := familyYear,
    extra := [ToGlobal.Social.family26],
    absent := [{ oecd := .payroll, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }, { oecd := .propertyRecurrent, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }, { oecd := .wealth, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }, { oecd := .estate, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }, { oecd := .transactions, why := "Acts 2025 (37, none fiscal besides the 2025/26 Appropriation and 2024/25 Supplementary Appropriation Acts: no Income Tax, Consumption Tax, Customs and Excise, Retirement Fund or new-tax Act); (builder B13)" }],
    notes := ["Tonga 2026: kernel 2.10.0 dated model; family statuses in ToGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := ToGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ToGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end ToGlobal.Y2026

namespace ToGlobal
open TaxKernel TaxKernel.Global

/-- Tonga with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end ToGlobal
