import TaxKernel.Global2
import VuGlobal.Model

/-!
# VU: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/vu.json` (rows of build/bB15/gap_snapshot.json) by builder B15. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/vu_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5121 Excise tax | same (B): Screen (reviewer R18): the 2026 Budget Speech (MFEM, 7.11.2025) revenue section (paras 41-46) announces no tax rate or base |
| 1200 corporate income tax and withholding | same (B): Screen (reviewer R18): the 2026 Budget Speech (MFEM, 7.11.2025) revenue section (paras 41-46) announces no tax rate or base |
-/

namespace VuGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((VuGlobal.model.families.filter fun f => ["5121 Excise tax", "1200 corporate income tax and withholding"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Value Added Tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise tax" => .replace ((VuGlobal.model.families.filter (·.name == "5121 Excise tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Value Added Tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Screen (reviewer R18): the 2026 Budget Speech (MFEM, 7.11.2025) revenue section (paras 41-46) announces no tax rate or base measure for 2026: VAT stays the main tax, with compliance through the Vanuatu Sales Monitoring System and a new Tax Administration System; other items are citizenship and mini ... (builder B15, B)" } })
  | "1200 corporate income tax and withholding" => .replace ((VuGlobal.model.families.filter (·.name == "1200 corporate income tax and withholding")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Value Added Tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Screen (reviewer R18): the 2026 Budget Speech (MFEM, 7.11.2025) revenue section (paras 41-46) announces no tax rate or base measure for 2026: VAT stays the main tax, with compliance through the Vanuatu Sales Monitoring System and a new Tax Administration System; other items are citizenship and mini ... (builder B15, B)" } })
  | "5111 VAT" =>
    .same "Screen (reviewer R18): the 2026 Budget Speech (MFEM, 7.11.2025) revenue section (paras 41-46) announces no tax rate or base measure for 2026: VAT stays the main tax, with compliance through the Vanuatu Sales Monitoring System and a new Tax Administration System; other items are citizenship and mini ... (builder B15, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (VuTax.country.computeWith args c).toJson) "VNPF Act Cap. 189 s. 25 (1), (1A) as amended by Act No. 25 of 2025 (Extraordinary Gazette No. 11 of 15.12.2025; VNPF consolidated edition 2026): the employee pays 6 % of remuneration from the January 2026 contribution (4 % to December 2025: VNPF press release); VT 3,000 monthly floor of s. 25 (2) unchanged; no income tax act in either year (2026 Budget Speech revenue measures, reviewer R18); the 1.x line (6 %) is the 2026 line (reviewer R20, A; builder B17)",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "still no employer social security tax: the VNPF remains a provident fund crediting members individual accounts (non-tax, as in 2025). (builder B17)" }, { oecd := .payroll, why := "Screen (reviewer R18): the 2026 Budget Speech (MFEM, 7.11.2025) revenue section (paras 41-46) announces no tax rate or base measure for 2026: VAT stays the main tax, with compliance through the Vanua ... (builder B15)" },
               { oecd := .wealth, why := "Screen (reviewer R18): the 2026 Budget Speech (MFEM, 7.11.2025) revenue section (paras 41-46) announces no tax rate or base measure for 2026: VAT stays the main tax, with compliance through the Vanua ... (builder B15)" },
               { oecd := .estate, why := "Screen (reviewer R18): the 2026 Budget Speech (MFEM, 7.11.2025) revenue section (paras 41-46) announces no tax rate or base measure for 2026: VAT stays the main tax, with compliance through the Vanua ... (builder B15)" },
               { oecd := .cit, why := "Screen (reviewer R18): the 2026 Budget Speech (MFEM, 7.11.2025) revenue section (paras 41-46) announces no tax rate or base measure for 2026: VAT stays the main tax, with compliance through the Vanua ... (builder B15)" }],
    notes := ["VU 2026: kernel 2.10.0 dated model; family statuses in VuGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := VuGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (VuGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end VuGlobal.Y2026

namespace VuGlobal
open TaxKernel TaxKernel.Global

/-- VU with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end VuGlobal
