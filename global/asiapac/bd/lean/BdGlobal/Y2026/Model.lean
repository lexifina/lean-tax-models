import BdGlobal.Model
import BdGlobal.Y2026.Pit
import BdGlobal.Y2026.Req70AdvanceTaxInterest

/-!
# Bangladesh: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/bd.json` (Finance Act 2026, Act No. 96 of 2026); owner threshold input `owners/BD/vat_cycle/bd_cfg.json` and evidence `owners/BD/VAT_2026_THRESHOLDS.md`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bd_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: income year 2026-27, s. 78 rebate 10 % / Tk 7.50 lakh (FA 2026 s. 61) | `Y2026.Pit` |
| 1200 corporate | company rates kept, non-resident withholding C |
| other families | unknown |
-/

namespace BdGlobal.Y2026
open TaxKernel TaxKernel.Global


def carryRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def carryInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := carryRaw g.raw, household := { g.household with year := 2025, raw := carryRaw g.household.raw } }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "FA 2026 Schedule 2 para (ঘ) (tax years 2026-27 to 2030-31) keeps the company rates the 2025 model applies (A); non-resident deduction sections not among those FA 2026 amends (Finance Act 2026 (Act 96 of 2026, gazette 30.6.2026; Bengali OCR): its section headers list every ITA 2023 section it amends (reviewer D2); B)"
  | "4400 tax on stock-exchange transactions (ITA 2023 s. 137)" =>
    .same "ITA2023 s137 names collection from stock-exchange members at payment; Act89/2026 s85 changes only its rate; FA2026 s80 inserts distinct137ka. Generic seller disposals do not establish this collection; owners/BD/EXCHANGE_COLLECTION.md"
  | "4400 transfer duties on property" =>
    .same "stamp duty on conveyances not amended by FA 2026; Finance Act 2026 (Act 96 of 2026, gazette 30.6.2026; Bengali OCR): its section headers list every ITA 2023 section it amends (reviewer D2) (B)"
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "carried forward, 2026 unverified; 2025 customs schedule retained pending primary2026 schedule"
  | "5111 VAT and 5112 turnover tax" => .replace (BdGlobal.Consumption.families.map fun f =>
      { f with run := fun a g p => (BdGlobal.Consumption.carriedCharges2026 (carryInput g)).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; 2025 calendar input retained" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    extra := [BdGlobal.Y2026.Req70AdvanceTaxInterest.family],
    absent := [{ oecd := .payroll, why := "Not levied: FA 2026 creates no payroll tax; Finance Act 2026 (Act 96 of 2026, gazette 30.6.2026; Bengali OCR): its section headers list every ITA 2023 section it amends (reviewer D2) (B)" }],
    notes := ["Bangladesh 2026: kernel 2.10.0 dated model; family statuses in BdGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BdGlobal.Corporate.unsupported args g ++ BdGlobal.Transfers.unsupported args g ++ BdGlobal.Capital.unsupported args g ++ BdGlobal.Consumption.carriedUnsupported2026 (carryInput g) ++ ((BdGlobal.Customs.unsupported args (carryInput g)).map (fun s => s ++ "; carried tariff schedule, 2026 unverified")) ++ BdGlobal.Y2026.Req70AdvanceTaxInterest.unsupported args g }

def model : GlobalModel := BdGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end BdGlobal.Y2026

namespace BdGlobal
open TaxKernel TaxKernel.Global

/-- Bangladesh with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BdGlobal
