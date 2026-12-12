import MtGlobal.Model
import MtGlobal.Y2026.Social
import MtGlobal.Y2026.Req58Childcare14n
import MtGlobal.Y2026.Req76Rental20
import TaxKernel.Global2

/-!
# Malta: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mt.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mt_cfg.json`.

| 2025 family | 2026 |
|---|---|
| VAT | unchanged (A, consolidation to Act III of 2026) | |
| excise | unchanged (B, TEDB) | |
| CIT | unchanged (B); art. 14 (1) (n) childcare cap on `employerChildcareFees` (30 Nov) | `Y2026.Childcare` |
| PIT | art. 56 (1) tables of Act III of 2026 transcribed (NVG, 2026-11-25); contributions and allowance at 2025 values (B) | |
| others | unknown | |
-/

namespace MtGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" =>
    .same "VAT Act Cap. 406 art. 19 (18 %) and Eighth Schedule as in the legislation.mt consolidation listing amendments up to Act III of 2026 (A); TEDB VAT MT 2026 categories unchanged; excise: TEDB MT situation 1. 7. 2026 rate values identical to 1. 7. 2025 (tobacco 4134 only derived shares moved; alcohol, energy unchanged) (B)"
  | "1200 Income tax (companies)" =>
    .replace [Req58Childcare14n.family.reuse 2026 "ITA Cap. 123 art. 56 (1) (c): 35 %; TEDB CIT MT 2026 rate section unchanged (B)"]
  | "5200 Annual circulation licence fee" => .same "Cap. 368 Fourth Schedule items 1A, 1B and 2 as consolidated through Act III of 2026 (legislation.mt, read 2026-11-22): Act III of 2026 art. 38 (a), (b) only add caravans and motor homes to the headings of items 1A and 2 and replace item 3; the M1 amounts are those of 2025 (research c2025/mt.json entry 7, A)"
  | "1200 Withholding on services paid abroad (none)" => .same "no withholding on fees for services paid to non-residents in 2026: malta-law HEAD (2026-11-16) versions of Cap. 372 (to 10.3.2026), Cap. 123 (to 10.3.2026) and S.L. 372.14 (to 1.1.2026) searched: FSS rule 2 (emoluments only), Cap. 372 art. 5 (research c2025/mt.json entry 5, B)"
  | "1200 Withholding on payments abroad (interest, royalties) (pass 8)" =>
    .same "malta-law commit file lists 2025-26 (git diff --word-diff of the Act III of 2026 commits): Cap. 123 art. 12 (1) (c) (i) word for word unchanged by Act III of 2026 (errata reviewer L3 mt 4, A)"
  | "4400 Duty on documents and transfers (sole residence)" =>
    .same "malta-law commit file lists 2025-26 (git diff --word-diff of the Act III of 2026 commits): Cap. 364 art. 32 untouched (errata reviewer L3 mt 10, A)"
  | "4400 Duty on documents and transfers" =>
    .same "malta-law commit file lists 2025-26 (git diff --word-diff of the Act III of 2026 commits): Cap. 364 art. 32 untouched (errata reviewer L3 mt 11, A)"
  | "1200 Withholding on dividends (none) (pass 8)" =>
    .same "\"No WHT is imposed on dividends distributed by Maltese companies (except for distributions of untaxed income to resident persons other than companies)\"; full imputation (PwC withholding taxes 30.9.2026), as in 2025. (Reviewer R15; builder B13, B)"
  | "2200 employer contributions (gap pass)" => .replace [MtGlobal.Y2026.Social.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (MtTax.country.computeWith args { c with year := 2026 }).toJson) "ITA Cap. 123 art. 56 (1) (a) (i)-(iii), (b) (i)-(v) as amended by Act III of 2026 (applicable from year of assessment 2027: income of 2026), read in malta-law HEAD cap/123/56.md (legislation.mt consolidation) 2026-11-25 (NVG; A for the tables; B: employee contributions, Children's Allowance and dividend thresholds kept at 2025 values)",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (none added or removed; one new excise item, smokeless tobacco (taxId 6980), heading 5121), so the 2025 hea ... (builder B13)" }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in Malta\" (PwC 30.9.2026). (builder B13)" }, { oecd := .estate, why := "\"There are no inheritance, estate, or gift taxes in Malta\" (PwC 30.9.2026); heirs pay stamp duty on immovables (5 %), booked under 4400. (builder B13)" }] ++ [{ oecd := .propertyRecurrent, why := "4100: no recurrent property tax in 2026: PwC Malta 30.9.2026, as for 2025 (reviewer R15, B) (reviewer G1)" }],
    notes := ["Malta 2026: kernel 2.10.0 dated model; family statuses in MtGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MtGlobal.Consumption.unsupported args g ++ MtGlobal.Other.lcNotes [] g ++ MtGlobal.Y2026.Social.notes26 g }

def model : GlobalModel := (MtGlobal.Cover.wrapModel 2026 (MtGlobal.model0.forYear plan)).withFamily MtGlobal.Y2026.Req76Rental20.family

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MtGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MtGlobal.Y2026

namespace MtGlobal
open TaxKernel TaxKernel.Global

/-- Malta with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MtGlobal
