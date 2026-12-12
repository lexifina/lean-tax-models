import FmGlobal.Model
import TaxKernel.Global2

/-!
# Micronesia (Federated States of): tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: owners/FM/IMPORT_REVIEW.md; actual country input asiapac/tools/specs/FM_2026.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/FM_2026.json`.

| 2025 family | 2026 |
|---|---|
| PIT, corporate income tax, employer social contributions | unchanged existing .same evidence |
| National import duties | PL13-60 replacement read; 2025/2026 scheduled rates |
-/

namespace FmGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 employer social contributions" =>
    .same "Complete list screen (reviewer R9): the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective from January 2025 to 27.10.2026 (P.L. 23-74.. 23-167 and 24-01 .. 24-136, saved research/src/fm/r9/pl_ ... (builder B12, B)"
  | "1200 corporate income tax and withholding" =>
    .same "Complete list screen (reviewer R9): the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective from January 2025 to 27.10.2026 (P.L. 23-74.. 23-167 and 24-01 .. (research B; builder B12, hand tie)"
  | "5120 FSM national import duties" =>
    .same "PL13-60 §1 effective 2005-01-01; enacted text and DOFA consolidated §221 read; scheduled cigarette increases end 2015. Congress23/24 screen through PL24-136 effective2026-10-27 found no further §221 amendment. Both keys use corrected rates."
  | "1100 additional domestic wage items" =>
    .same "54FSMC112 PL21-250 effective2021-01-01;121/122 and53FSMC603/901/902/904 unchanged in read Congress chain through PL24-136 effective2026-10-27; owners/FM/INCOME_ITEMS_REVIEW.md."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Complete list screen (reviewer R9): the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective from January 2025 to 27.10.2026 (P.L. 23-74.. 23-167 and 24-01 .. 24-136, saved research/src/fm/r9/pl_2025_26.tsv) are 150 appropriation or allottee changes and amendments of titles 3, 6, 9, 10, 24, 41, ... (research B; builder B12)",
    families := familyYear,
    absent := [{ oecd := .vat, why := "Complete list screen (reviewer R9): the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective fr ... (builder B12)" }],
    notes := ["Micronesia (Federated States of) 2026: kernel 2.10.0 dated model; family statuses in FmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => FmGlobal.model.unsupported args g }

def model : GlobalModel := FmGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (FmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end FmGlobal.Y2026

namespace FmGlobal
open TaxKernel TaxKernel.Global

/-- Micronesia (Federated States of) with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end FmGlobal
