import CrGlobal.Model
import TaxKernel.Global2
import CrGlobal.Y2026.PitLine
import CrGlobal.Y2026.Capital
import CrGlobal.Y2026.Social
import CrGlobal.Y2026.Property

namespace CrGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global CrGlobal.Consumption
/-! Key 2026 (builder 5, research c2025/cr.json entry 3, A): DE 45458-H (1.2.2026), 45734-H (1.5.2026), 45878-H
(1.8.2026), 45978-H (1.11.2026); cigarettes DGH-RES-0019-2026: 26,19 CRC from 1.4.2026. -/
def fuelWin26 : List (String × String × String × Int × Int × Int) :=
  [("2025-11-01", "2026-02-01", "DE 45246-H", 25750, 15250, 7350),
   ("2026-02-01", "2026-05-01", "DE 45458-H", 25950, 15375, 7400),
   ("2026-05-01", "2026-08-01", "DE 45734-H", 25725, 15250, 7325),
   ("2026-08-01", "2026-11-01", "DE 45878-H", 25975, 15400, 7400),
   ("2026-11-01", "", "DE 45978-H", 25850, 15325, 7375)]
def cigWin26 : List (String × String × String × Int) :=
  [("2025-04-01", "2026-04-01", "MH-DGH-RES-0023-2025", 2692), ("2026-04-01", "", "DGH-RES-0019-2026", 2619)]
/-- Ley 7972 art. 1 (SINALEVI ficha 41967 v104–v108, MH-DGH-RES-0055-2025 through MH-DGH-RES-0060-2026;
DE 29463-H art. 6 quarterly windows 1 Feb / 1 May / 1 Aug / 1 Nov). -/
def alcWin26 : List (String × String × String × Int × Int × Int) :=
  [("2025-11-01", "2026-02-01", "MH-DGH-RES-0055-2025", 366, 436, 510),
   ("2026-02-01", "2026-05-01", "MH-DGH-RES-0004-2026", 369, 439, 514),
   ("2026-05-01", "2026-08-01", "MH-DGH-RES-0025-2026", 366, 435, 510),
   ("2026-08-01", "2026-11-01", "MH-DGH-RES-0040-2026", 369, 439, 515),
   ("2026-11-01", "", "MH-DGH-RES-0060-2026", 367, 437, 513)]
/-- Ley 8114 art. 9 & 11 b) bottled non-alcoholic drinks 2026 (DE 45356-H, 45681-H, 45830-H, 45949-H, SINALEVI). -/
def drinkWin26 : List (String × String × String × Int × Int) :=
  [("", "2026-04-01", "DE 45356-H", 2099, 1557),
   ("2026-04-01", "2026-07-01", "DE 45681-H", 2076, 1540),
   ("2026-07-01", "2026-10-01", "DE 45830-H", 2088, 1549),
   ("2026-10-01", "", "DE 45949-H", 2091, 1551)]
def cr26 : List ExciseRule := crFuel fuelWin26 ++ crCig cigWin26 ++ crAlc alcWin26
-- guards: each 2026 window (100 l; 100 cigarettes; 1 L alcohol); the January window is the last 2025 one
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((crFuel fuelWin26).filter (·.good == .petrol)).map (fun e => e.dutyOn { good := .petrol, amount := 80000, quantity := 100000 } {}) == [25750, 25950, 25725, 25975, 25850]
#guard ((crFuel fuelWin26).filter (·.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 60000, quantity := 100000 } {}) == [15250, 15375, 15250, 15400, 15325]
#guard ((crFuel fuelWin26).filter (·.good == .heatingOil)).map (fun e => e.dutyOn { good := .heatingOil, amount := 50000, quantity := 100000 } {}) == [7350, 7400, 7325, 7400, 7375]
#guard (crCig cigWin26).map (fun e => e.dutyOn { good := .cigarettes, amount := 9000, quantity := 100000 } {}) == [2692, 2619]
#guard ((crAlc alcWin26).filter (fun e => e.good == .beer && e.maxAbvBp == 1500)).map (fun e => e.dutyOn { good := .beer, amount := 2000, quantity := 1000, abvBp := 500 } {}) == [183, 184, 183, 184, 183]
#guard ((crAlc alcWin26).filter (fun e => e.good == .wine && e.minAbvBp == 1500)).map (fun e => e.dutyOn { good := .wine, amount := 10000, quantity := 1000, abvBp := 2000 } {}) == [872, 878, 870, 878, 874]
#guard ((crAlc alcWin26).filter (fun e => e.good == .spirits && e.minAbvBp == 3000)).map (fun e => e.dutyOn { good := .spirits, amount := 20000, quantity := 1000, abvBp := 4000 } {}) == [2040, 2056, 2040, 2060, 2052]
#guard drinkWin26.map (fun (f, t, d, rg, ro) => (crDrinkRule f t d rg ro true).dutyOn { good := .nonAlcoholic, amount := 100000, quantity := 100000 } {}) == [8396, 8304, 8352, 8364]
#guard drinkWin26.map (fun (f, t, d, rg, ro) => (crDrinkRule f t d rg ro false).dutyOn { good := .nonAlcoholic, amount := 100000, quantity := 100000 } {}) == [6228, 6160, 6196, 6204]
#guard (crTobOtherRule "2026-04-01" "" "MH-DGH-RES-0019-2026" 2619 false).dutyOn { good := .tobaccoOther, amount := 50000, quantity := 100000 } {} == 2619
#guard (crTobOtherRule "2026-04-01" "" "MH-DGH-RES-0019-2026" 2619 true).dutyOn { good := .tobaccoOther, amount := 500000, quantity := 0 } { massG := 6811 } == 261900
end CrGlobal.Y2026.Excise

/-!
# Costa Rica: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cr.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/cr_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (A) | Y2026/PitLine.lean, Y2026/Pit/ |
| IVA | unchanged (A, SINALEVI 2026) | |
| CIT | unchanged (A) | |
| stacked gains, others | unknown | |
-/

namespace CrGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((CrGlobal.model.families.filter fun f => ["Impuesto sobre el Valor Agregado", "1200 Impuesto sobre las utilidades"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impuesto a la propiedad de vehículos (período 2025, car, age 1)", "Impuesto a la propiedad de vehículos (período 2025, car, age 15)", "Impuesto a la propiedad de vehículos (período 2025, car, age 2)", "Impuesto a la propiedad de vehículos (período 2025, car, age 4)", "Impuesto a la propiedad de vehículos (período 2025, car, age 6)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto sobre el Valor Agregado" => .replace ((CrGlobal.model.families.filter (·.name == "Impuesto sobre el Valor Agregado")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impuesto a la propiedad de vehículos (período 2025, car, age 1)", "Impuesto a la propiedad de vehículos (período 2025, car, age 15)", "Impuesto a la propiedad de vehículos (período 2025, car, age 2)", "Impuesto a la propiedad de vehículos (período 2025, car, age 4)", "Impuesto a la propiedad de vehículos (período 2025, car, age 6)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: Ley 7092 art. 59 b), c), g), h), j) identical in SINALEVI v83 vs v80 (errata reviewer L3 cr 5, A)" else "") ++ "; 2026: Ley 6826 SINALEVI consolidated text versión 31 de 31 (reform notes to Ley 10712 of 7 April 2026, which only adds art. 9 inc. 13, outside the modelled goods): art. 10 13 %, art. 11 reduced rates unchanged (A)" } })
  | "1200 Impuesto sobre las utilidades" => .replace ((CrGlobal.model.families.filter (·.name == "1200 Impuesto sobre las utilidades")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impuesto a la propiedad de vehículos (período 2025, car, age 1)", "Impuesto a la propiedad de vehículos (período 2025, car, age 15)", "Impuesto a la propiedad de vehículos (período 2025, car, age 2)", "Impuesto a la propiedad de vehículos (período 2025, car, age 4)", "Impuesto a la propiedad de vehículos (período 2025, car, age 6)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: Ley 7092 art. 59 b), c), g), h), j) identical in SINALEVI v83 vs v80 (errata reviewer L3 cr 5, A)" else "") ++ "; 2026: Ley 7092 SINALEVI versión 83 de 83 (read 2026-11-20; prints the 2026 amounts of Decreto 45333-H): art. 15 a) 30 % and art. 59 withholding rates unchanged; art. 15 b) small-company progressive bands and CRC 119174000 gross-income ceiling now use Decreto 45333-H art. 3 (A)" } })
  | "5121 Impuesto único a los combustibles y tabaco" => .replace [CrGlobal.Consumption.exF CrGlobal.Y2026.Excise.cr26 CrGlobal.Y2026.Excise.drinkWin26 CrGlobal.Y2026.Excise.cigWin26]
  | "1100 ganancias de capital (Ley 7092 arts. 28 bis, 30, 31 ter)" =>
    .same "Ley 7092 arts. 6 d), 15 c), 27 ter (2)(a)(ii), 28 bis, 29 bis, 30, 30 bis, 31 ter: SINALEVI v83 vs v80 identical (errata reviewer L3 cr 1 & owncr, A)"
  | "2200 Ley de Protección al Trabajador (employer)" =>
    .same "Ley 7983 arts. 3, 13 c) (SINALEVI v145867, an id older than 2025: no 2025-26 version) (errata reviewer L3 cr 16, A)"
  | "3000 FODESAF, IMAS and INA (employer)" =>
    .same "Ley 5662 art. 15 b) 5 % untouched by Leyes 10705 (2025) and 10875 (16.3.2026, arts 2 and 5 only), SINALEVI v150444; Ley 4760 (v143291) and Ley 6868 (v142854) versions predate 2025 (errata reviewer L3 cr 17, A)"
  | "2200 CCSS and Banco Popular (employer)" => .replace CrGlobal.Y2026.Social.families
  | "5200 impuesto a la propiedad de vehículos" => .replace CrGlobal.Y2026.Property.families
  | "1100 capital income and gains stacked on the 1.x model" => .replace [CrGlobal.Y2026.Capital.capF26]
  | "4100/4400 bienes inmuebles y traspasos (Leyes 7509, 6999)" => .same "Ley 7509 art. 23 (0,25 %, SINALEVI v148757 Vigente) and Ley 6999 arts. 6-8 (1,5 % split 0,75 % buyer / 0,75 % seller, SINALEVI v89981 Vigente): unchanged in 2026 (owncr, A)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Decreto 45333-H (La Gaceta 229): Ley 7092 art. 33 salary scale 918 000 / 1 347 000 / 2 364 000 / 4 727 000, art. 34 credits 1 710 / 2 590; personas físicas con actividad lucrativa 6 244 000 / 8 329 000 / 10 414 000 / 20 872 000 (Ley 10667) (A); 1.x copy CrGlobal/Y2026/Pit (build/b2/cr_patch26.py); employee IVM 4,33 % from 1.1.2026 (Reglamento IVM Transitorio XI 2026-2028, OCR, B; errata reviewer L5 cr 15, builder 5); CCSS health 5,50 % (Reglamento 7082 art. 62, SINALEVI v32/146812 Vigente) and Banco Popular 1 % (Ley 4351 art. 5 b, SINALEVI v22/130484 Vigente) confirmed unchanged in 2026 (owncr, A)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "Not levied in 2026 (owncr, A): Ley 7092 (SINALEVI v83/148972, Vigente 2026) art. 6 e) (\"no se considerarán ingresos afectos a este impuesto, las herencias, los legados y los bienes gananciales\") and art. 28 bis inc. 10 (\"Las herencias, los legados y las donaciones respecto de sus perceptores y del donante\"), with no separate estate, inheritance or gift tax statute; corroborated by OECD Revenue Statistics CRI.csv (heading 4300 = 0.0, 2021–2024)." },
               { oecd := .wealth, why := "Not levied in 2026 (owncr, A): Constitución Política de Costa Rica art. 121 inc. 13 (SINALEVI v147492: exclusive legislative power to establish national taxes); no statute levies a recurrent tax on net wealth (Ley 8683 Impuesto Solidario applies only to residential real-estate construction > CRC 143M per DE 45358-H and is classified under 4100); corroborated by OECD Revenue Statistics CRI.csv (heading 4200 = 0.0, 2021–2024)." },
               { oecd := .propertyOther, why := "Not levied in 2026 (owncr, B): OECD Revenue Statistics CRI.csv (DSD_REV_LAC@DF_REVCRI v2.1, general government S13, heading 4500 = 0.0 in 2021–2024); no non-recurrent property tax statute enacted for 2026." },
               { oecd := .salesTax, why := "Not levied in 2026 (owncr, A): Ley 9635 Título I (SINALEVI ficha 87720, v150648) comprehensively reformed Ley 6826 into IVA (5111, SINALEVI v31/150649 Vigente 2026); corroborated by OECD Revenue Statistics CRI.csv (heading 5112 = 0.0, 2021–2024)." }],
    notes := ["Costa Rica 2026: kernel 2.10.0 dated model; family statuses in CrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => CrGlobal.RealProperty.notes g ++ CrGlobal.Consumption.unsupported args g ++ CrGlobal.Corporate.unsupported args g ++ (if g.household.adults.any (·.wages > 0) || g.entity == .company then ["employer CCSS 9.25 % + 5.58 %, Banco Popular 0.5 %, LPT 1.5 % + 3 %, FODESAF 5 %, IMAS 0.5 %, INA 1.5 % (households: INA applied, employer size unknown); agricultural INA rate, the minimum contribution base and the INS work-risk premium not applied"] else []) ++ droppedNotes args g ++ CrGlobal.Y2026.Property.unsupported args g ++ CrGlobal.Capital.unsupported args g }

def model : GlobalModel := CrGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CrGlobal.Y2026

namespace CrGlobal
open TaxKernel TaxKernel.Global

/-- Costa Rica with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CrGlobal
