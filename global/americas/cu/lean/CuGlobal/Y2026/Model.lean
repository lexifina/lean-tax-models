import CuGlobal.Model
import CuGlobal.Y2026.PitLine
import TaxKernel.Global2

/-!
# Cuba: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | unknown: the Ley 181/2025 ISIP scale is for income obtained in 2025 (builder_query) | |
| others | unknown (research unknown) | |
-/

namespace CuGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5112 impuestos sobre las Ventas y los Servicios" =>
    .same "Ley 113 itself: no amending Ley or Decreto-Ley in the MFP list for 2025-26 (B)."
  | "1200 Impuesto sobre Utilidades" =>
    .same "Ley 113 itself: no amending Ley or Decreto-Ley in the MFP list for 2025-26 (B).; Ley 113 itself: no amending Ley or Decreto-Ley in the MFP list for 2025-26 (B)."
  | "2200 Contribución a la Seguridad Social" =>
    .same "Ley 113 itself: no amending Ley or Decreto-Ley in the MFP list for 2025-26 (B)."
  | "3000 Impuesto por la Utilización de la Fuerza de Trabajo" =>
    .same "Ley 113 itself: no amending Ley or Decreto-Ley in the MFP list for 2025-26 (B)."
  | "4400 transmisión de bienes" =>
    .same "Ley 113 itself: no amending Ley or Decreto-Ley in the MFP list for 2025-26 (B)."
  | "4300 herencias" =>
    .same "Ley 113 itself: no amending Ley or Decreto-Ley in the MFP list for 2025-26 (B)."
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace [CuGlobal.Y2026.capF26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (k26.computeWith args c).toJson) pitEvidence26,
    families := familyYear,
    absent := [{ oecd := .vat, why := "Gazette 2026 resolutions (MFP Res. 160, 161, 172 of 2026, resumen and text read in Chrome) all use the Impuesto sobre las Ventas (no VAT, no input credit)" }],
    notes := ["Cuba 2026: kernel 2.10.0 dated model; family statuses in CuGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] }

def model : GlobalModel := CuGlobal.model.forYear plan

#guard (CuGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CuGlobal.Y2026

namespace CuGlobal
open TaxKernel TaxKernel.Global

/-- Cuba with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end CuGlobal
