import CoGlobal.Model
import CoGlobal.Y2026.PitLine
import CoGlobal.Y2026.Property
import CoGlobal.Y2026.Consumption
import CoGlobal.Y2026.Social
import CoGlobal.Y2026.Capital
import CoGlobal.Y2026.Transfers

/-!
# Colombia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

DIAN 000238 de 2025).

| 2025 family | 2026 |
|---|---|
| PIT | changed | UVT 2026 52.374 threaded through the 1.x copy; rates not re-read; SMMLV 2026 not read |
| 4200 impuesto al patrimonio | changed: UVT 2026 (Y2026/Property.lean) | ET 292-3 to 296-3 |
| every other family | unknown (co.json: not researched) | |
-/

namespace CoGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4200 impuesto al patrimonio" => .replace CoGlobal.Y2026.Property.families
  | "5121 impuestos departamentales al consumo (licores, vinos, cigarrillos)" => .replace CoGlobal.Y2026.Consumption.families
  | "Impuesto sobre las Ventas (IVA)" =>
    .same "ET art. 468 (19 %), art. 468-1 (5 %), arts. 424, 426, 476, 477 unchanged (DIAN consolidated text 2026-11)"
  | "5121 impuesto nacional al consumo (restaurantes), bebidas ultraprocesadas azucaradas, cervezas, gasolina y ACPM, carbono" =>
    .replace [CoGlobal.Y2026.Consumption.exciseF26]
  | "1200 Impuesto sobre la renta (personas jurídicas)" =>
    .same "ET art. 240 (35 %) and arts. 406-408 (withholding on payments abroad) unchanged (DIAN consolidated text 2026-11)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace [CoGlobal.Y2026.Capital.capF26]
  | "1100 ganancias ocasionales (ET arts. 300, 311-1, 314)" =>
    .replace [CoGlobal.Y2026.Capital.goF26]
  | "2200 employer pension and health contributions" =>
    .replace [CoGlobal.Y2026.Social.sscF26]
  | "5200 impuesto sobre vehículos automotores" =>
    .replace [CoGlobal.Y2026.Transfers.vehF26]
  | "4100 impuesto predial unificado (Bogotá)" =>
    .replace [CoGlobal.Y2026.Transfers.predialF26]
  | "4400 gravamen a los movimientos financieros (GMF)" => .same "ET arts. 871, 872 (4 x 1.000), 874, 879 num. 1 as in the DIAN normograma copy of 2026-11-22: unchanged; the 350 UVT cap uses UVT 2026 = 52 374 (Res. DIAN 000238/2025) inside the family (kernel maintainer K1)"
  | "3000 aportes parafiscales (Caja, SENA, ICBF)" =>
    .replace [CoGlobal.Social.paraFamily CoGlobal.Y2026.Social.smmlv26] -- ET art. 114-1: «menos de diez (10) salarios mínimos mensuales legales vigentes»; Decretos 1469/2025 y 0159/2026, art. 1: «$1.750.905».
  | "4300 Ganancia ocasional (herencias, legados y donaciones) (F1)" => .same "ganancia ocasional 15 % unchanged in 2026 (PwC Colombia 21.7.2026; the 2026 emergency-decree measures touch VAT, liquor and tobacco and the equity tax only)"
  | "5113 Impuesto de industria y comercio, avisos y tableros (Bogotá)" =>
    .same "Acuerdo 65 de 2002 art. 3 and Acuerdo 780 de 2020 arts. 6, 7 (tariff of 2024 and later years) apply to the year 2026; the CIIU tariff of Acuerdo 1084 de 2026 art. 21 applies to yearly filers from 1 January 2027"
  | "4400 impuesto de registro (Ley 223 de 1995)" => .same "Ley 223 de 1995 arts. 226-230 (art. 230 as amended by Ley 2069 de 2020 art. 3) unchanged for 2026 (Senado consolidated text read 2 December 2026)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "ET art. 241 brackets, art. 206 num. 10 (790 UVT), art. 336 (1.340 / 72 UVT), art. 387 (32 UVT), art. 206 num. 5 and art. 254-1 converted at the UVT 2026 = $52.374 (Res. DIAN 000238 de 2025, ET art. 868; pit); ET art.241 tariff and exact upper endpoints read from current DIAN compilation and Ley2010/2019 art.34 original table; year2026 UVT read in Res.DIAN000238/2025 art.1; exact COP calculation retained before ET868 declaration/absolute-value approximations; SMMLV 2026 not read (FSP thresholds and 25-SMMLV cap at 2025 values): B. 1.x copy CoGlobal/Y2026/Pit (year threaded through the UVT)",
    families := familyYear,
    absent := [],
    notes := ["Colombia 2026: kernel 2.10.0 dated model; family statuses in CoGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => CoGlobal.F1Gifts18.notes26 g ++ CoGlobal.Flows.notes g ++ CoGlobal.Property.unsupported args g ++ CoGlobal.Consumption.deptNotes g ++ CoGlobal.Y2026.Social.unsupported g ++ CoGlobal.Capital.unsupported args g ++ CoGlobal.Y2026.Transfers.predialNotes26 args g }

def model : GlobalModel := CoGlobal.model.forYear plan

#guard (CoGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CoGlobal.Y2026

namespace CoGlobal
open TaxKernel TaxKernel.Global

/-- Colombia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end CoGlobal
