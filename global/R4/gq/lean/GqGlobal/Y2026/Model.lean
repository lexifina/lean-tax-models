import TaxKernel.Global2
import GqGlobal.Model

/-!
# GQ: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/gq.json` (rows of build/bX3/gap_snapshot.json) by builder X3. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/gq_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 4200 Impuesto sobre el Patrimonio | same (B): 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, GNQ, general government S13, headi |
-/

namespace GqGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GqGlobal.model.families.filter fun f => ["4200 Impuesto sobre el Patrimonio"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impuesto sobre Transmisiones Patrimoniales (inmuebles)", "Impuesto sobre el Valor Añadido", "Impuesto especial (bebidas alcohólicas)", "Impuesto especial (bebidas no alcohólicas)", "Impuesto especial (cerveza, recargo)", "Impuesto especial (tabaco)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4200 Impuesto sobre el Patrimonio" => .replace ((GqGlobal.model.families.filter (·.name == "4200 Impuesto sobre el Patrimonio")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impuesto sobre Transmisiones Patrimoniales (inmuebles)", "Impuesto sobre el Valor Añadido", "Impuesto especial (bebidas alcohólicas)", "Impuesto especial (bebidas no alcohólicas)", "Impuesto especial (cerveza, recargo)", "Impuesto especial (tabaco)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if (["Retenciones a no residentes", "Impuesto sobre Sociedades", "INSESO employer contribution (21,5 % of wages, all branches, no ceiling)", "Impuesto sobre Bienes Inmuebles, urban property (0,05 % of 30 % of land and building value)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, GNQ, general government S13, heading 4200, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. (reviewer RF; builder X3, B)") } })
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 income tax and employee contributions are applied on the 2026 key; no 2026 source was read",
    families := familyYear,
    absent := [] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, GNQ, general government S13, heading 4300, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years.  Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X3)" }],
    notes := ["GQ 2026: kernel 2.10.0 dated model; family statuses in GqGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := GqGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GqGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GqGlobal.Y2026

namespace GqGlobal
open TaxKernel TaxKernel.Global

/-- GQ with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end GqGlobal
