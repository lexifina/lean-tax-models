import CoGlobal.Consumption

/-!
# Colombia 2026: departmental consumption taxes on liquor, wine and cigarettes (builder 5, research c2025/co.json entry 3)
* Ley 788/2002 art. 50 (Ley 1816/2016 art. 20), DGAF Certificacion 003 de 9.12.2025 (IPC 2025 5,30 %), from 1.1.2026:
  licores $360, vinos $243 per degree per 750 cc (per litre of pure alcohol $48 000, $32 400); ad valorem 25 % / 20 %
  unchanged (Ley 1816 art. 20 on the Senado text, live 2026-11-22: no modification note).
* Ley 223/1995 art. 211, DGAF Certificacion 004 de 11.12.2025: cigarettes $4 446 per pack of 20 from 1.1.2026 (value from
  a secondary source; agrees with the statutory update: 4 068 x (1 + 5,30 % + 4 points) = 4 446.3); ad valorem 10 %.
-/

namespace CoGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global CoGlobal CoGlobal.Consumption

def licores26 : ExciseRule := { licores25 with perUnitNum := 48000, statute := "Ley 788/2002 arts. 49, 50 (Ley 1816/2016 arts. 19, 20): $360 per degree of alcohol per 750 cc from 1.1.2026 (DGAF Certificacion 003 de 9.12.2025) + 25 % of the price without the consumption tax (DANE-certified price per 750 cc; the line price taken)" }
def vinos26 : ExciseRule := { vinos25 with perUnitNum := 32400, statute := "Ley 788/2002 arts. 49, 50 (Ley 1816/2016 arts. 19, 20): $243 per degree of alcohol per 750 cc from 1.1.2026 (DGAF Certificacion 003 de 9.12.2025) + 20 % of the price without the consumption tax (DANE-certified price per 750 cc; the line price taken)" }
def cigarrillos26 : ExciseRule := { cigarrillos25 with perUnitNum := 4446, statute := "Ley 223/1995 art. 211 (Ley 1819/2016 art. 347): $4 446 per pack of 20 from 1.1.2026 (DGAF Certificacion 004 de 11.12.2025; value from a secondary source) + Ley 1393/2010 art. 6 (Ley 1819 art. 348): 10 % of the retail price (DANE-certified; the line price taken)" }
def deptRules26 : List ExciseRule := [licores26, vinos26, cigarrillos26]
def families : List Family := [deptF deptRules26]

-- 2026: 750 ml at 40 % for $100 000: 14 400 (= 360 x 40) + 25 % x (85 600 / 1.25 = 68 480) = 17 120; wine 2 916 (= 243 x 12)
-- + 20 % x floor(37 084 / 1.2 = 30 903) = 6 180; cigarettes 4 446 + 1 200. The same cases in 2025: 30 944, 8 976, 5 268.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard licores26.dutyOn { good := .spirits, amount := 100000, quantity := 750, abvBp := 4000 } {} == 31520
#guard vinos26.dutyOn { good := .wine, amount := 40000, quantity := 750, abvBp := 1200 } {} == 9096
#guard cigarrillos26.dutyOn { good := .cigarettes, amount := 12000, quantity := 20000 } {} == 5646
#guard licores25.dutyOn { good := .spirits, amount := 100000, quantity := 750, abvBp := 4000 } {} == 30944
#guard cigarrillos25.dutyOn { good := .cigarettes, amount := 12000, quantity := 20000 } {} == 5268
#guard licores26.adValoremBp == licores25.adValoremBp && vinos26.adValoremBp == vinos25.adValoremBp


/-! National excise 2026 (builder 5, errata reviewer L2 co 4-8): the 2025 family `exciseF` with the 2026 values.
* ET art. 513-4 (UVT indexation), Res. DIAN 000247 de 2025 art. 1: sugary drinks per 100 ml $40 (5 g to under 9 g),
  $68 (9 g or more) from 1.1.2026 (2025: $38 / $65) (A).
* Res. DIAN 000003 de 2026 art. 1 (Ley 1607 art. 168, Ley 1819 art. 219 par. 1): from 1 Feb 2026 gasolina corriente
  $801,27, ACPM $766,93 per gallon; art. 2 (Ley 1819 art. 222 par. 1, Ley 2277 art. 48): carbon $210,00 (gasolina),
  $237,34 (ACPM) per gallon. January 2026 keeps the Res. 000008 de 2025 values (A).
* INC restaurants (ET art. 512-9, 8 %) and beer (Ley 223 art. 190, 48 %) unchanged (DIAN consolidated texts 2026-11, A).
-/
def bebidas26 : ExciseRule :=
  { bebidas with sugarBands := [(0, 0, 1), (5000, 400, 1), (9000, 680, 1)], statute :="ET art. 513-1, 513-3, 513-4 (Ley 2277 de 2022 art. 54): 2026 per 100 ml: under 5 g added sugar $0; 5 g to under 9 g $40; 9 g or more $68 (Res. DIAN 000247 de 2025 art. 1; errata reviewer L2 co 6, A)" }
def r26 : String := "DIAN Res. 000003 de 2026 art. "
def gas26 : ExciseRule := fuelRule .petrol ingNac 80127 (some (TaxKernel.Global.CalDay.ymd 2026 2 1)) none (r26 ++ "1 (Ley 1607 art. 168, Ley 1819 art. 219 par. 1): gasolina corriente $801,27 per gallon from 1 Feb 2026")
def acpm26 : ExciseRule := fuelRule .diesel ingNac 76693 (some (TaxKernel.Global.CalDay.ymd 2026 2 1)) none (r26 ++ "1: ACPM $766,93 per gallon from 1 Feb 2026")
def cGas26 : ExciseRule := fuelRule .petrol carbono 21000 (some (TaxKernel.Global.CalDay.ymd 2026 2 1)) none (r26 ++ "2 (Ley 1819 art. 222 par. 1, Ley 2277 art. 48): gasolina $210,00 per gallon from 1 Feb 2026")
def cAcpm26 : ExciseRule := fuelRule .diesel carbono 23734 (some (TaxKernel.Global.CalDay.ymd 2026 2 1)) none (r26 ++ "2: ACPM $237,34 per gallon from 1 Feb 2026")
/-- A 2025 rate (Res. 000008 de 2025) closed on 31 Jan 2026. -/
def to26 (r : ExciseRule) : ExciseRule := { r with validTo := (some (TaxKernel.Global.CalDay.ymd 2026 2 1)), statute := r.statute ++ ", to 31 Jan 2026 (Res. 000003 de 2026)" }
def fuelRules26 : List ExciseRule := [to26 gas25, gas26, to26 acpm25, acpm26, to26 cGas25, cGas26, to26 cAcpm25, cAcpm26]
def evNat26 : String := "; 2026: unchanged (DIAN consolidated texts 2026-11; errata reviewer L2 co 4, 5, A)"

def exciseF26 : Family :=
  { name := exciseF.name, covers := [.excise],
    run := fun _ g _ =>
      (g.consumption.filterMap fun s => if s.good == .restaurants then
        some (charge .excise "Impuesto nacional al consumo (restaurantes)" s.amount id (fun _ => incRest s) (event := s.good.name)
          (bearer := .consumer) (statute := "ET art. 512-1 num. 3, art. 512-9 (8 % of the precio total de consumo, included in the list price), art. 426 (excluded from IVA)" ++ evNat26)) else none)
      ++ exciseRuleCharges [bebidas26] g
      ++ exciseRuleCharges fuelRules26 g
      ++ (g.consumption.filterMap fun s => if s.good == .beer then
        some (charge .excise "Impuesto al consumo de cervezas" s.amount id (fun _ => cerveza s) (event := s.good.name)
          (bearer := .consumer) (statute := "Ley 223 de 1995 arts. 189 (base: precio de venta al detallista, tax included), 190 (cervezas 48 %)" ++ evNat26)) else none) }

-- 334 l from 1 Feb 2026 (2025 guards: 67 268, 64 384, 17 464, 19 736); January at the 2025 rate (31 l: 6 243)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gas26.dutyOn { good := .petrol, amount := 0, quantity := 334000 } {} == 70698
#guard acpm26.dutyOn { good := .diesel, amount := 0, quantity := 334000 } {} == 67668
#guard cGas26.dutyOn { good := .petrol, amount := 0, quantity := 334000 } {} == 18529
#guard cAcpm26.dutyOn { good := .diesel, amount := 0, quantity := 334000 } {} == 20941
#guard (to26 gas25).dutyOn { good := .petrol, amount := 0, quantity := 31000 } {} == 6243
#guard (to26 gas25).validTo == (some (TaxKernel.Global.CalDay.ymd 2026 2 1)) && gas26.validFrom == (some (TaxKernel.Global.CalDay.ymd 2026 2 1))
-- sugary drinks, 2 l: $68 x 20 = 1 360 at 10 g, $40 x 20 = 800 at 6 g (2025: 1 300, 760)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bebidas26.dutyOn { good := .nonAlcoholic, amount := 9000, quantity := 2000 } { sugarMg100ml := 10000 } == 1360
#guard bebidas26.dutyOn { good := .nonAlcoholic, amount := 9000, quantity := 2000 } { sugarMg100ml := 6000 } == 800
#guard bebidas.dutyOn { good := .nonAlcoholic, amount := 9000, quantity := 2000 } { sugarMg100ml := 10000 } == 1300
#guard exciseF26.name == exciseF.name

end CoGlobal.Y2026.Consumption
