import EtGlobal.Model
import EtGlobal.Y2026.Pit
import EtGlobal.Y2026.Req97Proc1395

/-!
# Ethiopia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/et.json` (research F: MoR proclamation uploads via Internet Archive, 22.10.2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/et_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x, Schedule A) | unchanged, EFY 2019 label (B) | `Y2026.Pit` |
| excise, BIT + non-resident WHT, dividends, interest | unchanged (research F, B) |
| VAT, stamp duty, employer pension | unknown |
-/

namespace EtGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise tax" =>
    .same "Excise Tax Proclamation 1186/2020 as amended by 1287/2023 First Schedule: no later proclamation touching it among the Ministry of Revenue's proclamation uploads archived 22.10.2026 (Internet Archive); Proclamation 1434/2026 amends tax administration only (read); list completeness not proven (research F, B)"
  | "1200 Business income tax (bodies)" =>
    .same "Income Tax Proclamation 979/2016 art. 19 (1) 30 % and art. 52 (2) (as replaced by 1395/2025, from 7.8.2025): no later proclamation touching it among the Ministry of Revenue's proclamation uploads archived 22.10.2026 (Internet Archive); Proclamation 1434/2026 amends tax administration only (read); list completeness not proven (research F, B)"
  | "1100 Schedule D dividend income tax (10 % to 6 August 2025, 15 % from 7 August)" =>
    .same "Income Tax Proclamation 979/2016 art. 57 as replaced by 1395/2025 (from 7.8.2025): no later proclamation touching it among the Ministry of Revenue's proclamation uploads archived 22.10.2026 (Internet Archive); Proclamation 1434/2026 amends tax administration only (read); list completeness not proven (research F, B)"
  | "1100 Schedule D interest income tax (10 % from 7 August 2025)" =>
    .same "Income Tax Proclamation 979/2016 art. 58 as replaced by 1395/2025 (from 7.8.2025): no later proclamation touching it among the Ministry of Revenue's proclamation uploads archived 22.10.2026 (Internet Archive); Proclamation 1434/2026 amends tax administration only (read); list completeness not proven (research F, B)"
  | "1100 Schedule D individual listed-share gain" =>
    .same "Proclamation 979/2016 art. 59 as amended by 1395/2025 art. 2(23), new art. 61(2)-(3),(7), 15% from 7 August 2025; Ministry income-tax register archived 22 October 2026 lists 979/2016 and 1395/2025 in force; 1434/2026 amends tax administration"
  | "1100 Schedule B individual typed building rent" =>
    .same "Proclamation 979/2016 arts. 13,15(1),(5)-(7), 1395/2025 art. 2(8), new art. 14(2); unchanged in the Ministry income-tax register archived 22 October 2026"
  | "5111 Value Added Tax" =>
    .same "MoR proclamation register (Internet Archive 22.10.2026) shows no VAT or stamp-duty amendment after Proc. 1341/2024 and 612/2008; POESSA law page (22.7.2026) no amendment of Proc. 1268/2022 (reviewer M5, B)"
  | "4400 Stamp duty on the registration of title to property (2 % of the value, on the transferee)" =>
    .same "MoR proclamation register (Internet Archive 22.10.2026) shows no VAT or stamp-duty amendment after Proc. 1341/2024 and 612/2008; POESSA law page (22.7.2026) no amendment of Proc. 1268/2022 (reviewer M5, B)"
  | "2200 Private Organization Employees' Pension Fund, employer contribution (11 %)" =>
    .same "MoR proclamation register (Internet Archive 22.10.2026) shows no VAT or stamp-duty amendment after Proc. 1341/2024 and 612/2008; POESSA law page (22.7.2026) no amendment of Proc. 1268/2022 (reviewer M5, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    extra := [EtGlobal.Y2026.Req97Proc1395.family],
    absent := [],
    notes := ["Ethiopia 2026: kernel 2.10.0 dated model; family statuses in EtGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun _ g => EtGlobal.rentalCoverageNotes g ++ EtGlobal.shareGainNotes g ++ EtGlobal.Y2026.Req97Proc1395.notes g }

def model : GlobalModel := EtGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (EtGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end EtGlobal.Y2026

namespace EtGlobal
open TaxKernel TaxKernel.Global

/-- Ethiopia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end EtGlobal
