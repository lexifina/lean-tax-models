import VeGlobal.Model
import TaxKernel.Global2

/-!
# Venezuela: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ve.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ve_cfg.json`.

| 2025 family | 2026 |
|---|---|
| VAT | unchanged (B, CIAT) | same |
| CIT | unchanged (B, CIAT) | same |
| PIT | same (B): tarifa N. 1 in U.T., U.T. Bs 43 (COT art. 3 Par. 3; no 2026 providencia to 2.11.2026) (reviewer R4 ve pit; builder B5) | |
| 1100 capital income stacked on the 1.x | replace (B): the 2025 family on the 2026 PIT (reviewer R4 ve 0; builder B5) | |
| others | unknown | |
-/

namespace VeGlobal.Y2026
open TaxKernel TaxKernel.Global


def ev0 : String := "2026: the tarifa N. 1 and the U.T. (Bs 43) as in 2025 (no ISLR reform, no new U.T. in the 2026 gacetas to 2.11.2026; COT art. 3 Par. 3), so the 2025 stacked family runs on the 2026 PIT (pit .same) (reviewer R4 ve 0, B)"

/-- Entry 0 (builder B5): the 2026 PIT is the 2025 global PIT (`pit := .same`), so the 2025 stacked family prices on
it; its charges cite the 2026 evidence. -/
def capF26 : Family :=
  { VeGlobal.Capital.capF with
    run := fun a g p => (VeGlobal.Capital.capF.run a g p).map fun ch => { ch with statute := ch.statute ++ "; " ++ ev0 } }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto al Valor Agregado" =>
    .same "Impuesto al Valor Agregado: rate unchanged for 2026 (research ve.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)"
  | "1200 Impuesto sobre la renta (compañías)" =>
    .same "1200 Impuesto sobre la renta (compañías): rate unchanged for 2026 (research ve.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)"
  | "1100 capital income and gains stacked on the 1.x model" => .replace [capF26]
  | "3000 contribución especial (Ley de Protección de las Pensiones)" =>
    .same "sumarios of all 273 gacetas of 2026 (2.1-2.11.2026, ordinarias and extraordinarias; research/src/ve/r4/g/, held by R4) screened item by item: tax acts in 2026 are only Decreto 5.207 (IVA/import exoneration for listed goods), Ley de Reforma de la Ley Orgánica de Hidrocarburos (G.O. 6.978 Ext., 29 ... (Reviewer R5; bulk builder, B)"
  | "4200 impuesto a los grandes patrimonios" =>
    .same "sumarios of all 273 gacetas of 2026 (2.1-2.11.2026, ordinarias and extraordinarias; research/src/ve/r4/g/, held by R4) screened item by item: tax acts in 2026 are only Decreto 5.207 (IVA/import exoneration for listed goods), Ley de Reforma de la Ley Orgánica de Hidrocarburos (G.O. 6.978 Ext., 29 ... (Reviewer R5; bulk builder, B)"
  | "2200 IVSS, Régimen Prestacional de Empleo and INCES (employer) (reviewer F3)" => .replace [VeGlobal.F3Wages15.family26]
  | "1200 Withholding on payments to non-residents (reviewer F3)" => .replace [VeGlobal.F3Company4.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Reviewer R4 ve pit (B): the sumarios of all 273 Gacetas Oficiales of 2026 to 2.11.2026 hold no ISLR reform and no SENIAT providencia re-setting the U.T.; ISLR tarifa N. 1 (art. 50), desgravamen (art. 58) and rebajas (art. 59) in U.T. as the 1.x model; COT 2020 art. 3 Par. 3 (U.T. in force at the close of the year): Bs 43 (in force since 2.6.2025) for 2026 as for 2025, as the 2025 global PIT feeds the 1.x (veUT); ISLR text not re-read (builder B5)",
    families := familyYear,
    absent := [],
    notes := ["Venezuela 2026: kernel 2.10.0 dated model; family statuses in VeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => VeGlobal.F3Company4.notes26 g ++ VeGlobal.F3Wages15.notes26 g ++ [] ++ VeGlobal.Capital.unsupported args g }

def model : GlobalModel := VeGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (VeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"
-- builder B5: the 2026 PIT is the 2025 global PIT (U.T. Bs 43): 1 774 U.T. of wages (Bs 76 282) pay 50 U.T. = Bs 2 150
#guard jsonIncomeTax (model.pit [] VeGlobal.gUT) == 2150 && jsonIncomeTax (VeGlobal.model.pit [] VeGlobal.gUT) == 2150
#guard capF26.name == VeGlobal.Capital.capF.name
#guard (capF26.run [] { id := "g", household := { id := "g" } } []).length == 0

end VeGlobal.Y2026

namespace VeGlobal
open TaxKernel TaxKernel.Global

/-- Venezuela with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end VeGlobal
