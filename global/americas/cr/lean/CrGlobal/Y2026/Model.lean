import CrGlobal.Model
import TaxKernel.Global2
import CrGlobal.Y2026.PitLine
import CrGlobal.Y2026.Capital
import CrGlobal.Y2026.Social
import CrGlobal.Y2026.Property

namespace CrGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global CrGlobal.Consumption
/-! Key 2026 (research entry 3): DE 45458-H (1.2.2026), 45734-H (1.5.2026), 45878-H
(1.8.2026), 45978-H (1.11.2026); cigarettes DGH-RES-0019-2026: 26,19 CRC from 1.4.2026. -/
def fuelWin26 : List (String × String × String × Int × Int) :=
  [("2025-11-01", "2026-02-01", "DE 45246-H", 25750, 15250), ("2026-02-01", "2026-05-01", "DE 45458-H", 25950, 15375),
   ("2026-05-01", "2026-08-01", "DE 45734-H", 25725, 15250), ("2026-08-01", "2026-11-01", "DE 45878-H", 25975, 15400),
   ("2026-11-01", "", "DE 45978-H", 25850, 15325)]
def cigWin26 : List (String × String × String × Int) :=
  [("2025-04-01", "2026-04-01", "MH-DGH-RES-0023-2025", 2692), ("2026-04-01", "", "DGH-RES-0019-2026", 2619)]
def cr26 : List ExciseRule := crFuel fuelWin26 ++ crCig cigWin26
-- guards: each 2026 window (100 l; 100 cigarettes); the January window is the last 2025 one
#guard ((crFuel fuelWin26).filter (·.good == .petrol)).map (fun e => e.dutyOn { good := .petrol, amount := 80000, quantity := 100000 } {}) == [25750, 25950, 25725, 25975, 25850]
#guard ((crFuel fuelWin26).filter (·.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 60000, quantity := 100000 } {}) == [15250, 15375, 15250, 15400, 15325]
#guard (crCig cigWin26).map (fun e => e.dutyOn { good := .cigarettes, amount := 9000, quantity := 100000 } {}) == [2692, 2619]
end CrGlobal.Y2026.Excise

/-!
# Costa Rica: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed | Y2026/PitLine.lean, Y2026/Pit/ |
| IVA | unchanged (SINALEVI 2026) | |
| CIT | unchanged | |
| stacked gains, others | unknown | |
-/

namespace CrGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((CrGlobal.model.families.filter fun f => ["Impuesto sobre el Valor Agregado", "1200 Impuesto sobre las utilidades"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impuesto a la propiedad de vehículos (período 2025, car, age 1)", "Impuesto a la propiedad de vehículos (período 2025, car, age 15)", "Impuesto a la propiedad de vehículos (período 2025, car, age 2)", "Impuesto a la propiedad de vehículos (período 2025, car, age 4)", "Impuesto a la propiedad de vehículos (período 2025, car, age 6)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto sobre el Valor Agregado" => .replace ((CrGlobal.model.families.filter (·.name == "Impuesto sobre el Valor Agregado")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impuesto a la propiedad de vehículos (período 2025, car, age 1)", "Impuesto a la propiedad de vehículos (período 2025, car, age 15)", "Impuesto a la propiedad de vehículos (período 2025, car, age 2)", "Impuesto a la propiedad de vehículos (período 2025, car, age 4)", "Impuesto a la propiedad de vehículos (período 2025, car, age 6)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: Ley 7092 art. 59 c), g), h), j) identical in SINALEVI v83 vs v80" else "") ++ "; 2026: Ley 6826 SINALEVI consolidated text versión 31 de 31 (reform notes to Ley 10712 of 7 April 2026, which only adds art. 9 inc. 13, outside the modelled goods): art. 10 13 %, art. 11 reduced rates unchanged" } })
  | "1200 Impuesto sobre las utilidades" => .replace ((CrGlobal.model.families.filter (·.name == "1200 Impuesto sobre las utilidades")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impuesto a la propiedad de vehículos (período 2025, car, age 1)", "Impuesto a la propiedad de vehículos (período 2025, car, age 15)", "Impuesto a la propiedad de vehículos (período 2025, car, age 2)", "Impuesto a la propiedad de vehículos (período 2025, car, age 4)", "Impuesto a la propiedad de vehículos (período 2025, car, age 6)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: Ley 7092 art. 59 c), g), h), j) identical in SINALEVI v83 vs v80" else "") ++ "; 2026: Ley 7092 SINALEVI versión 83 de 83 (read 2026-11-20; prints the 2026 amounts of Decreto 45333-H): art. 15 a) 30 % and art. 59 withholding rates unchanged; art. 15 b) small-company progressive bands and CRC 119174000 gross-income ceiling now use Decreto 45333-H art. 3 (A)" } })
  | "5121 Impuesto único a los combustibles y tabaco" => .replace [CrGlobal.Consumption.exF CrGlobal.Y2026.Excise.cr26]
  | "1100 ganancias de capital (Ley 7092 arts. 28 bis, 30, 31 ter)" =>
    .same "Ley 7092 arts. 28 bis, 30, 30 bis, 31 ter: SINALEVI v83 vs v80 identical"
  | "2200 Ley de Protección al Trabajador (employer)" =>
    .same "Ley 7983 arts. 3, 13 c) (SINALEVI v145867, an id older than 2025: no 2025-26 version)"
  | "3000 FODESAF, IMAS and INA (employer)" =>
    .same "Ley 5662 art. 15 b) 5 % untouched by Leyes 10705 (2025) and 10875 (16.3.2026, arts 2 and 5 only), SINALEVI v150444; Ley 4760 (v143291) and Ley 6868 (v142854) versions predate 2025"
  | "2200 CCSS and Banco Popular (employer)" => .replace CrGlobal.Y2026.Social.families
  | "5200 impuesto a la propiedad de vehículos" => .replace CrGlobal.Y2026.Property.families
  | "1100 capital income and gains stacked on the 1.x model" => .replace [CrGlobal.Y2026.Capital.capF26]
  | "4100/4400 bienes inmuebles y traspasos (Leyes 7509, 6999)" => .same "PwC WWTS Costa Rica (reviewed 30.6.2026): impuesto sobre bienes inmuebles 0,25 % and traspasos 1,5 % unchanged; costa-rica-law: no 2025-26 commit on Leyes 7509, 6999 (kernel maintainer K2b)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Decreto 45333-H (La Gaceta 229): Ley 7092 art. 33 salary scale 918 000 / 1 347 000 / 2 364 000 / 4 727 000, art. 34 credits 1 710 / 2 590; personas físicas con actividad lucrativa 6 244 000 / 8 329 000 / 10 414 000 / 20 872 000 (Ley 10667) (A); 1.x copy CrGlobal/Y2026/Pit; employee IVM 4,33 % from 1.1.2026 (Reglamento IVM Transitorio XI 2026-2028, OCR, B); CCSS health and Banco Popular employee rates 2026 not read",
    families := familyYear,
    absent := [{ oecd := .estate, why := "Not levied in 2026: Deloitte Costa Rica Highlights 2026 (updated January 2026, a 2026-reviewed guide): \"There is no inheritance tax or estate tax.\" As in the 2025 model." }],
    notes := ["Costa Rica 2026: kernel 2.10.0 dated model; family statuses in CrGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => CrGlobal.RealProperty.notes g ++ CrGlobal.Consumption.exNotes g ++ droppedNotes args g ++ CrGlobal.Y2026.Property.unsupported args g ++ CrGlobal.Capital.unsupported args g }

def model : GlobalModel := CrGlobal.model.forYear plan

#guard (CrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CrGlobal.Y2026

namespace CrGlobal
open TaxKernel TaxKernel.Global

/-- Costa Rica with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end CrGlobal
