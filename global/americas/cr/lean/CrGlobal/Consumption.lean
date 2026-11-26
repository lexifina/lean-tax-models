import CrGlobal.Pit
import TaxKernel.Global2

/-!
# Costa Rica 2025: Impuesto sobre el Valor Agregado (5111); selective and fuel taxes incomplete

Source: Ley 6826, Ley de Impuesto al Valor Agregado (texto del Título I de la Ley 9635), SINALEVI (PGR) consolidated
text, ficha 32526, versión 31 de 31 (id 150649), fetched 2026-11-21 from the SINALEVI endpoint
`/ResultadosNormativa/_CargarTextoCompleto` (ARCHIVE_INDEX.tsv). The reform
notes in the text run to Ley 10712 of 7 April 2026, which only adds art. 9 inc. 13 (breast-cancer screening, outside the
modelled goods); Leyes 10479, 10512, 10579 (2024) precede 2025.
* **Art. 10**: "La tarifa del impuesto es del trece por ciento (13%)".
* **Art. 11**: 4 % on (1 a) domestic air tickets and (1 b) "Los servicios de salud privados"; 2 % on (2 a) "Los
  medicamentos", (2 b) private education (Ley 10479 of 2024), (2 c) "Las primas de seguros personales"; 1 % on (3 b) the
  canasta básica goods.
* **Art. 8 (exempt)**: inc. 3 interest and commissions on loans and credit; inc. 9 rent of dwellings where the monthly
  rent is at most 1.5 salario base (above that, on the whole rent); inc. 11 "El suministro de energía eléctrica
  residencial, siempre que el consumo mensual sea igual o inferior a 280 kW/h"; inc. 12 residential water up to 30 m3;
  inc. 24 regulated land passenger transport; inc. 25 "Los libros con independencia de su formato".
* **Art. 9 inc. 12 (no sujeción)**: fuels taxed under Ley 8114 chapter I (impuesto único a los combustibles).
* Food read as the canasta básica (1 %; other food 13 %: lower bound, flagged); education read as private (2 %; public
  education is exempt under art. 8 inc. 31: upper bound); the electricity, water and rent caps are not modelled.
-/

namespace CrGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon CrGlobal

def vat : Vat :=
  { name := "Impuesto sobre el Valor Agregado", standard := 1300, reduced := 400, reduced2 := 200, superReduced := 100,
    classOf := fun gd => match gd with
      | .food => .superReduced
      | .health => .reduced
      | .medicines | .education | .insurance => .reduced2
      | .financial | .rent | .electricity | .water | .transport | .books | .petrol | .diesel => .exempt
      | _ => .standard }

def vatStatute : String := "Ley 6826 (texto Ley 9635) art. 10 (13 %), art. 11 (4 %, 2 %, 1 %), art. 8 inc. 3, 9, 11, 12, 24, 25 (exempt), art. 9 inc. 12 (fuel not subject); SINALEVI versión 31"

def vatF : Family := vatFamily "Impuesto sobre el Valor Agregado" vat vatStatute .vat .central

/-! 2025 fix (research entry 3): impuesto único a los combustibles (Ley 8114 art. 1), CRC per
litre re-set each quarter by Decreto Ejecutivo (rige 1 Feb / May / Aug / Nov), and the specific tax on cigarettes (Ley
9028 art. 22), CRC per unit re-set each year from 1 April by MH-DGH resolution; texts and tables read in SINALEVI.
Windows by the purchase date (an undated purchase is split by days): gasolina regular / diésel 260,25 / 154,00 (DE
44723-H, from 1.11.2024), 262,75 / 155,50 (DE 44866-H, 1.2.2025; DE 44973-H, 1.5.2025, same), 260,50 / 154,25 (DE
45104-H, 1.8.2025), 257,50 / 152,50 (DE 45246-H, 1.11.2025); cigarettes 26,59 (MH-DGH-RES-0014-2024) and 26,92 from
1.4.2025 (MH-DGH-RES-0023-2025). Petrol is read as gasolina regular (súper pays about 4,7 % more): lower bound.
Not modelled: alcohol (per ml of absolute alcohol, quarterly resolutions), bottled drinks, other tobacco, other fuels. -/
/-- `(from, to, decree, regular x 100, diesel x 100)` -/
def fuelWin25 : List (String × String × String × Int × Int) :=
  [("", "2025-02-01", "DE 44723-H", 26025, 15400), ("2025-02-01", "2025-08-01", "DE 44866-H / DE 44973-H", 26275, 15550),
   ("2025-08-01", "2025-11-01", "DE 45104-H", 26050, 15425), ("2025-11-01", "", "DE 45246-H", 25750, 15250)]
/-- `(from, to, resolution, CRC per unit x 100)` -/
def cigWin25 : List (String × String × String × Int) :=
  [("", "2025-04-01", "MH-DGH-RES-0014-2024", 2659), ("2025-04-01", "", "MH-DGH-RES-0023-2025", 2692)]
def crAmt (c : Int) : String := s!"{c / 100},{c % 100 / 10}{c % 10}"
def crFuel (w : List (String × String × String × Int × Int)) : List ExciseRule :=
  w.flatMap fun (f, t, d, r, di) =>
    [{ good := .petrol, name := "Impuesto único a los combustibles (gasolina)", perUnitNum := r, perUnitDen := 100, validFrom := f, validTo := t,
       statute := s!"Ley 8114 art. 1; {d}: gasolina regular {crAmt r} CRC por litro (petrol read as regular)" },
     { good := .diesel, name := "Impuesto único a los combustibles (diésel)", perUnitNum := di, perUnitDen := 100, validFrom := f, validTo := t,
       statute := s!"Ley 8114 art. 1; {d}: diésel {crAmt di} CRC por litro" }]
def crCig (w : List (String × String × String × Int)) : List ExciseRule :=
  w.map fun (f, t, d, c) =>
    { good := .cigarettes, name := "Impuesto específico sobre cigarrillos", perUnitNum := c, perUnitDen := 100, validFrom := f, validTo := t,
      statute := s!"Ley 9028 art. 22; {d}: {crAmt c} CRC por cigarrillo" }
def cr25 : List ExciseRule := crFuel fuelWin25 ++ crCig cigWin25
def exF (rules : List ExciseRule) : Family :=
  { name := "5121 Impuesto único a los combustibles y tabaco", covers := [.excise], run := fun _ g _ => exciseRuleCharges rules g }
def exNotes (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) "selective consumption taxes on alcohol and bottled drinks and the specific tax on tobacco other than cigarettes not modelled"
  ++ when (g.consumption.any fun s => s.good == .petrol) "impuesto único a los combustibles: petrol read as gasolina regular (súper pays about 4,7 % more): lower bound"

def families : List Family := [vatF, exF cr25]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .food) "food read as canasta básica goods at 1 % (art. 11 (3 b)); food outside the canasta is taxed at 13 % (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .electricity || s.good == .water || s.good == .rent) "residential electricity up to 280 kWh, water up to 30 m3 and rent up to 1.5 salario base a month are exempt; above those caps the whole amount is taxed at 13 %: read as within the caps (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .education) "education read as private (2 %); public education is exempt (art. 8 inc. 31)"
  ++ exNotes g

#guard vat.embedded { good := .clothing, amount := 1130 } == 130
#guard vat.embedded { good := .health, amount := 1040 } == 40
#guard vat.embedded { good := .medicines, amount := 1020 } == 20
#guard vat.embedded { good := .food, amount := 1010 } == 10
#guard vat.embedded { good := .petrol, amount := 1130 } == 0

-- 2025 fix guards: 100 l of petrol / diesel in each 2025 window; 100 cigarettes before / from 1.4.2025
#guard ((crFuel fuelWin25).filter (·.good == .petrol)).map (fun e => e.dutyOn { good := .petrol, amount := 80000, quantity := 100000 } {}) == [26025, 26275, 26050, 25750]
#guard ((crFuel fuelWin25).filter (·.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 60000, quantity := 100000 } {}) == [15400, 15550, 15425, 15250]
#guard (crCig cigWin25).map (fun e => e.dutyOn { good := .cigarettes, amount := 9000, quantity := 100000 } {}) == [2659, 2692]
#guard (cr25.map (·.validFrom)).length == 10

end CrGlobal.Consumption
