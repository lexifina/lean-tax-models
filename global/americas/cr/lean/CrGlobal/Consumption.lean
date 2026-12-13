import CrGlobal.Sub
import CrGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Costa Rica 2025: Impuesto sobre el Valor Agregado (5111); selective and fuel taxes grade C

Source: Ley 6826, Ley de Impuesto al Valor Agregado (texto del Título I de la Ley 9635), SINALEVI (PGR) consolidated
text, ficha 32526, versión 31 de 31 (id 150649), fetched 2026-11-21 from the SINALEVI endpoint
`/ResultadosNormativa/_CargarTextoCompleto` (`cr/law/iva_ley6826_sinalevi_v150649.json`, ARCHIVE_INDEX.tsv). The reform
notes in the text run to Ley 10712 of 7 April 2026, which only adds art. 9 inc. 13 (breast-cancer screening, outside the
modelled goods); Leyes 10479, 10512, 10579 (2024) precede 2025. Grade A.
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
      | .financial | .rent | .electricity | .water | .transport | .books | .petrol | .diesel | .heatingOil => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Ley 6826 (texto Ley 9635) art. 10 (13 %), art. 11 (4 %, 2 %, 1 %), art. 8 inc. 3, 9, 11, 12, 24, 25 (exempt), art. 9 inc. 12 (fuel not subject); SINALEVI versión 31"

def vatF : Family := vatFamily "Impuesto sobre el Valor Agregado" vat vatStatute .vat .central

/-! 2025 fix (builder 5, research c2025/cr.json entry 3): impuesto único a los combustibles (Ley 8114 art. 1), CRC per
litre re-set each quarter by Decreto Ejecutivo (rige 1 Feb / May / Aug / Nov), and the specific tax on cigarettes (Ley
9028 art. 22), CRC per unit re-set each year from 1 April by MH-DGH resolution; texts and tables read in SINALEVI.
Windows by the purchase date (an undated purchase is split by days): gasolina regular / diésel 260,25 / 154,00 (DE
44723-H, from 1.11.2024), 262,75 / 155,50 (DE 44866-H, 1.2.2025; DE 44973-H, 1.5.2025, same), 260,50 / 154,25 (DE
45104-H, 1.8.2025), 257,50 / 152,50 (DE 45246-H, 1.11.2025); cigarettes 26,59 (MH-DGH-RES-0014-2024) and 26,92 from
1.4.2025 (MH-DGH-RES-0023-2025). Petrol is read as gasolina regular (súper pays about 4,7 % more): lower bound (B).
Not modelled (C): alcohol (per ml of absolute alcohol, quarterly resolutions), bottled drinks, other tobacco, other fuels. -/
/-- `(from, to, decree, regular x 100, diesel x 100, queroseno x 100)` -/
def fuelWin25 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 2 1)), "DE 44723-H", 26025, 15400, 7425),
   (some (TaxKernel.Global.CalDay.ymd 2025 2 1), (some (TaxKernel.Global.CalDay.ymd 2025 8 1)), "DE 44866-H / DE 44973-H", 26275, 15550, 7500),
   (some (TaxKernel.Global.CalDay.ymd 2025 8 1), (some (TaxKernel.Global.CalDay.ymd 2025 11 1)), "DE 45104-H", 26050, 15425, 7425),
   (some (TaxKernel.Global.CalDay.ymd 2025 11 1), none, "DE 45246-H", 25750, 15250, 7350)]
/-- `(from, to, resolution, CRC per unit x 100)` -/
def cigWin25 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 4 1)), "MH-DGH-RES-0014-2024", 2659), (some (TaxKernel.Global.CalDay.ymd 2025 4 1), none, "MH-DGH-RES-0023-2025", 2692)]
def crAmt (c : Int) : String := s!"{c / 100},{c % 100 / 10}{c % 10}"
def crFuel (w : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int × Int)) : List ExciseRule :=
  w.flatMap fun (f, t, d, r, di, q) =>
    [{ good := .petrol, name := "Impuesto único a los combustibles (gasolina)", perUnitNum := r, perUnitDen := 100, validFrom := f, validTo := t,
       statute := s!"Ley 8114 art. 1; {d}: gasolina regular {crAmt r} CRC por litro (petrol read as regular)" },
     { good := .diesel, name := "Impuesto único a los combustibles (diésel)", perUnitNum := di, perUnitDen := 100, validFrom := f, validTo := t,
       statute := s!"Ley 8114 art. 1; {d}: diésel {crAmt di} CRC por litro" },
     { good := .heatingOil, name := "Impuesto único a los combustibles (queroseno)", perUnitNum := q, perUnitDen := 100, validFrom := f, validTo := t,
       statute := s!"Ley 8114 art. 1; {d}: queroseno {crAmt q} CRC por litro" }]
def crCig (w : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int)) : List ExciseRule :=
  w.map fun (f, t, d, c) =>
    { good := .cigarettes, name := "Impuesto específico sobre cigarrillos", perUnitNum := c, perUnitDen := 100, validFrom := f, validTo := t,
      statute := s!"Ley 9028 art. 22; {d}: {crAmt c} CRC por cigarrillo" }
/-- Ley 7972 art. 1 (reformed Ley 8399 art. 1; SINALEVI ficha 41967 v100–v104): specific tax per ml of absolute
alcohol in 3 ABV bands (`<= 15 %`, `15 %–30 %`, `> 30 %`), updated quarterly on 1 Feb / 1 May / 1 Aug / 1 Nov
(DE 29463-H art. 6, reformed DE 31605-H; confirmed verbatim in MH-DGH-RES-0060-2026 Considerando IV).
`(from, to, resolution, rate<=15% x100, rate15-30% x100, rate>30% x100)` in CRC x 100 per ml (= CRC x 10 / 1 per L pure alcohol). -/
def alcWin25 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 2 1)), "MH-DGH-RES-0049-2024", 369, 441, 515),
   (some (TaxKernel.Global.CalDay.ymd 2025 2 1), (some (TaxKernel.Global.CalDay.ymd 2025 8 1)), "MH-DGH-RES-0001-2025 / MH-DGH-RES-0032-2025", 373, 445, 520),
   (some (TaxKernel.Global.CalDay.ymd 2025 8 1), (some (TaxKernel.Global.CalDay.ymd 2025 11 1)), "MH-DGH-RES-0045-2025", 370, 441, 516),
   (some (TaxKernel.Global.CalDay.ymd 2025 11 1), none, "MH-DGH-RES-0055-2025", 366, 436, 510)]
def crAlc (w : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int × Int)) : List ExciseRule :=
  w.flatMap fun (f, t, d, r1, r2, r3) =>
    [.beer, .wine, .spirits].flatMap fun gd =>
      [{ good := gd, name := "Impuesto específico sobre bebidas alcohólicas (<= 15 % ABV)",
         perUnitNum := r1 * 10, perUnitDen := 1, onPureAlcohol := true, minAbvBp := 0, maxAbvBp := 1500,
         validFrom := f, validTo := t,
         statute := s!"Ley 7972 art. 1 (Ley 8399); {d}: {crAmt r1} CRC por ml de alcohol absoluto (hasta 15 %)" },
       { good := gd, name := "Impuesto específico sobre bebidas alcohólicas (15 %-30 % ABV)",
         perUnitNum := r2 * 10, perUnitDen := 1, onPureAlcohol := true, minAbvBp := 1500, maxAbvBp := 3000,
         validFrom := f, validTo := t,
         statute := s!"Ley 7972 art. 1 (Ley 8399); {d}: {crAmt r2} CRC por ml de alcohol absoluto (más de 15 % y hasta 30 %)" },
       { good := gd, name := "Impuesto específico sobre bebidas alcohólicas (> 30 % ABV)",
         perUnitNum := r3 * 10, perUnitDen := 1, onPureAlcohol := true, minAbvBp := 3000, maxAbvBp := 100000,
         validFrom := f, validTo := t,
         statute := s!"Ley 7972 art. 1 (Ley 8399); {d}: {crAmt r3} CRC por ml de alcohol absoluto (más de 30 %)" }]
/-- Ley 8114 art. 9 & art. 11 b) (SINALEVI ficha 46631, v152939): specific tax per 250 ml consumption unit
(4 units/L) on packaged non-alcoholic beverages (milk and registered medical beverages exempt), updated quarterly
on 1 Jan / 1 Apr / 1 Jul / 1 Oct: `(from, to, decree, gaseosas x100 / 250ml, otras x100 / 250ml)`. -/
def drinkWin25 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 4 1)), "DE 44835-H", 2107, 1563),
   (some (TaxKernel.Global.CalDay.ymd 2025 4 1), (some (TaxKernel.Global.CalDay.ymd 2025 7 1)), "DE 44962-H", 2134, 1583),
   (some (TaxKernel.Global.CalDay.ymd 2025 7 1), (some (TaxKernel.Global.CalDay.ymd 2025 10 1)), "DE 45069-H", 2108, 1564),
   (some (TaxKernel.Global.CalDay.ymd 2025 10 1), none, "DE 45212-H", 2094, 1553)]
def crDrinkRule (f t : Option TaxKernel.Global.CalDay) (d : String) (rGas rOtr : Int) (isGas : Bool) : ExciseRule :=
  let r := if isGas then rGas else rOtr
  let cat := if isGas then "bebidas gaseosas" else "otras bebidas líquidas envasadas"
  { good := .nonAlcoholic,
    name := s!"Impuesto específico sobre bebidas envasadas sin alcohol ({cat})",
    perUnitNum := r * 4, perUnitDen := 100, validFrom := f, validTo := t,
    statute := s!"Ley 8114 art. 9 (unidad de consumo 250 ml = 4/L); {d}: {crAmt r} CRC por 250 ml ({cat})" }
def crDrinkCharges (w : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int)) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if s.good != .nonAlcoholic then [] else
    let isGas := CrGlobal.CrSub.ofText x.sub == CrGlobal.CrSub.«sweetenedDrinks» || CrGlobal.CrSub.ofText x.sub == CrGlobal.CrSub.«softDrinks» || CrGlobal.CrSub.ofText x.sub == CrGlobal.CrSub.«carbonated»
    let rules := w.map fun (f, t, d, rGas, rOtr) => crDrinkRule f t d rGas rOtr isGas
    (rules.filter (·.appliesTo g.year s x)).map (·.toCharge g.year s x)
/-- Ley 9028 art. 22 (SINALEVI v150193) & DE 37185 art. 31 (SINALEVI v141810): cigars/cigarillos (SAC 24.02, unit count
when `massG < 0`) pay the per-unit rate (`c / 100` CRC/unit); loose/other tobacco (SAC 24.01 & 24.03, when `massG >= 0`)
pays `massG / 0.6811` cigarette-equivalents (`perKgNum := c * 100000, perKgDen := 6811` CRC/kg). -/
def crTobOtherRule (f t : Option TaxKernel.Global.CalDay) (d : String) (c : Int) (byWeight : Bool) : ExciseRule :=
  if byWeight then
    { good := .tobaccoOther,
      name := "Impuesto específico sobre otros derivados del tabaco (por peso, 0,6811 g/cigarrillo)",
      perKgNum := c * 100000, perKgDen := 6811, validFrom := f, validTo := t,
      statute := s!"Ley 9028 art. 22; DE 37185 art. 31 (peso neto g / 0,6811); {d}: {crAmt c} CRC por cigarrillo equivalente" }
  else
    { good := .tobaccoOther,
      name := "Impuesto específico sobre cigarros y puros (por unidad)",
      perUnitNum := c, perUnitDen := 100, validFrom := f, validTo := t,
      statute := s!"Ley 9028 art. 22; DE 37185 art. 31 (SAC 24.02 por unidad); {d}: {crAmt c} CRC por unidad" }
def crTobOtherCharges (w : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int)) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if s.good != .tobaccoOther then [] else
    let byWeight := decide (0 ≤ x.massG)
    let rules := w.map fun (f, t, d, c) => crTobOtherRule f t d c byWeight
    (rules.filter (·.appliesTo g.year s x)).map (·.toCharge g.year s x)
def cr25 : List ExciseRule := crFuel fuelWin25 ++ crCig cigWin25 ++ crAlc alcWin25
def exF (rules : List ExciseRule) (drinks : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int) := [])
    (tobOther : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int) := []) : Family :=
  { name := "5121 Impuesto único a los combustibles y tabaco", covers := [.excise],
    run := fun _ g _ => exciseRuleCharges rules g ++ crDrinkCharges drinks g ++ crTobOtherCharges tobOther g }
def exNotes (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .tobaccoOther) "otros productos de tabaco (Ley 9028 art. 22, DE 37185 art. 31): massG >= 0 uses SAC 24.01/24.03 weight formula (g / 0,6811); unit quantity without massG uses SAC 24.02 per-unit cigar/cigarillo rate (tobacco extracts/juices excluded)"
  ++ when (g.consumption.any fun s => s.good == .beer || s.good == .wine || s.good == .spirits) "bebidas alcohólicas: Ley 7972 art. 1 specific tax per ml of absolute alcohol applied (requires abvBp > 0); Ley 7972 art. 9 10 % ISC (ex-factory/CIF base, art. 10) and INDER/IFAM levies not modelled (retail basket has no ex-factory price)"
  ++ when (g.consumption.any fun s => s.good == .nonAlcoholic) "bebidas envasadas sin alcohol (Ley 8114 art. 9): sub sweetenedDrinks/softDrinks uses bebidas gaseosas rate; generic nonAlcoholic uses otras bebidas líquidas envasadas rate (lower bound; milk and registered medical beverages exempt)"
  ++ when (g.consumption.any fun s => s.good == .petrol) "impuesto único a los combustibles: petrol read as gasolina regular (súper pays about 4,7 % more): lower bound"

def families : List Family := [vatF, exF cr25 drinkWin25 cigWin25]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied in 2025 (owncr, A): Ley 9635 Título I (SINALEVI ficha 87720, v150648) comprehensively reformed Ley 6826 (Impuesto General sobre las Ventas) into the Impuesto sobre el Valor Agregado (5111) effective 1 July 2019 (iva_ley6826_sinalevi_v150649.txt); corroborated by OECD Revenue Statistics CRI.csv (heading 5112 = 0.0, 2021–2024)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .food) "food read as canasta básica goods at 1 % (art. 11 (3 b)); food outside the canasta is taxed at 13 % (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .electricity || s.good == .water || s.good == .rent) "residential electricity up to 280 kWh, water up to 30 m3 and rent up to 1.5 salario base a month are exempt; above those caps the whole amount is taxed at 13 %: read as within the caps (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .education) "education read as private (2 %); public education is exempt (art. 8 inc. 31)"
  ++ exNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1130 } == 130
#guard vat.embedded { good := .health, amount := 1040 } == 40
#guard vat.embedded { good := .medicines, amount := 1020 } == 20
#guard vat.embedded { good := .food, amount := 1010 } == 10
#guard vat.embedded { good := .petrol, amount := 1130 } == 0

-- 2025 fix guards (builder 5): 100 l of petrol / diesel in each 2025 window; 100 cigarettes before / from 1.4.2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((crFuel fuelWin25).filter (·.good == .petrol)).map (fun e => e.dutyOn { good := .petrol, amount := 80000, quantity := 100000 } {}) == [26025, 26275, 26050, 25750]
#guard ((crFuel fuelWin25).filter (·.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 60000, quantity := 100000 } {}) == [15400, 15550, 15425, 15250]
#guard (crCig cigWin25).map (fun e => e.dutyOn { good := .cigarettes, amount := 9000, quantity := 100000 } {}) == [2659, 2692]
#guard (cr25.map (·.validFrom)).length == 50
-- Ley 7972 art. 1 alcohol excise 2025 guards (1 L = 1000 ml; 5 % beer = 50 ml alc, 20 % wine = 200 ml alc, 40 % spirits = 400 ml alc):
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((crAlc alcWin25).filter (fun e => e.good == .beer && e.maxAbvBp == 1500)).map (fun e => e.dutyOn { good := .beer, amount := 2000, quantity := 1000, abvBp := 500 } {}) == [184, 186, 185, 183]
#guard ((crAlc alcWin25).filter (fun e => e.good == .wine && e.minAbvBp == 1500)).map (fun e => e.dutyOn { good := .wine, amount := 10000, quantity := 1000, abvBp := 2000 } {}) == [882, 890, 882, 872]
#guard ((crAlc alcWin25).filter (fun e => e.good == .spirits && e.minAbvBp == 3000)).map (fun e => e.dutyOn { good := .spirits, amount := 20000, quantity := 1000, abvBp := 4000 } {}) == [2060, 2080, 2064, 2040]

-- Ley 8114 art. 9 bottled non-alcoholic drinks 2025 guards (100 L = 100000 ml = 400 units of 250 ml):
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard drinkWin25.map (fun (f, t, d, rg, ro) => (crDrinkRule f t d rg ro true).dutyOn { good := .nonAlcoholic, amount := 100000, quantity := 100000 } {}) == [8428, 8536, 8432, 8376]
#guard drinkWin25.map (fun (f, t, d, rg, ro) => (crDrinkRule f t d rg ro false).dutyOn { good := .nonAlcoholic, amount := 100000, quantity := 100000 } {}) == [6252, 6332, 6256, 6212]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .heatingOil, amount := 1130 } == 0
#guard ((crFuel fuelWin25).filter (·.good == .heatingOil)).map (fun e => e.dutyOn { good := .heatingOil, amount := 50000, quantity := 100000 } {}) == [7425, 7500, 7425, 7350]

-- Ley 9028 art. 22 & DE 37185 art. 31 tobaccoOther guards (2025): 100 cigars (unit) & 6811 g (= 10000 cig eq.) loose tobacco
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (crTobOtherRule (some (TaxKernel.Global.CalDay.ymd 2025 4 1)) none "MH-DGH-RES-0023-2025" 2692 false).dutyOn { good := .tobaccoOther, amount := 50000, quantity := 100000 } {} == 2692
#guard (crTobOtherRule (some (TaxKernel.Global.CalDay.ymd 2025 4 1)) none "MH-DGH-RES-0023-2025" 2692 true).dutyOn { good := .tobaccoOther, amount := 500000, quantity := 0 } { massG := 6811 } == 269200
#guard (crTobOtherRule none (some (TaxKernel.Global.CalDay.ymd 2025 4 1)) "MH-DGH-RES-0014-2024" 2659 true).dutyOn { good := .tobaccoOther, amount := 500000, quantity := 0 } { massG := 6811 } == 265900

end CrGlobal.Consumption
