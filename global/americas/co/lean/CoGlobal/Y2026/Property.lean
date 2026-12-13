import CoGlobal.Property
import TaxKernel.WellFormed
import CoGlobal.FamilyIds

/-! # Colombia 2026: impuesto al patrimonio (4200) at the 2026 UVT

Research co.json entry 17 (B): ET arts. 292-3, 294-3, 295-3 and 296-3 are written in UVT; the UVT for 2026 is $52.374
(Res. DIAN 000238 de 2025, ET art. 868), so every peso threshold moves by 5,17 %; the rates were not re-read for 2026
(B). Art. 296-3 itself keeps the 1,5 % band "durante los años 2023, 2024, 2025 y 2026". Same reading as the 2025
family otherwise (household as one taxpayer, wealth on 1 January). -/

namespace CoGlobal.Y2026.Property
open TaxKernel TaxKernel.Global AmerCommon CoGlobal

def uvt : Int := 52374

def wtScale : Schedule := Schedule.ofList [(0, 0), (72000 * uvt, 50), (122000 * uvt, 100), (239000 * uvt, 150)]

-- provenance: property (well-formedness of the parameter record)
theorem wtScale_valid : TaxKernel.Schedule.wf wtScale = true := by decide

def liquid : WealthTax := { name := "Impuesto al patrimonio", sched := wtScale }

-- provenance: property (well-formedness of the parameter record)
theorem liquid_valid : TaxKernel.Global.WealthTax.wf liquid = true := by decide
def wt : WealthTax := { name := "Impuesto al patrimonio", homeExempt := 12000 * uvt, sched := wtScale }

-- provenance: property (well-formedness of the parameter record)
theorem wt_valid : TaxKernel.Global.WealthTax.wf wt = true := by decide

def wtDue (as : List Asset) : Int := if liquid.netWealth as < 72000 * uvt then 0 else wt.gross as

def wealthF : Family :=
  { name := "4200 impuesto al patrimonio", id := some CoGlobal.FamilyIds.fam4200ImpuestoAlPatrimonio, covers := [.wealth],
    run := fun _ g _ =>
      if g.entity == .company || g.assets.isEmpty then [] else
      [charge .wealth wt.name (liquid.netWealth g.assets) (fun _ => wt.base g.assets) (fun _ => wtDue g.assets)
        (event := "1 January 2026")
        (statute := "ET arts. 292-3, 294-3 (72.000 UVT), 295-3 (home 12.000 UVT), 296-3 (0.5/1/1.5 %, 1,5 % through 2026); 2026: UVT $52.374 (Res. DIAN 000238 de 2025), rates not re-read (B)")] }

def families : List Family := [wealthF]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uvt == 52374
-- entry threshold: 72.000 UVT = 3.770.928.000 in 2026 (2025: 3.585.528.000): 3.700.000.000 of deposits taxed only in 2025
#guard wtDue [{ kind := .deposits, value := 3700000000 }] == 0
#guard CoGlobal.Property.wtDue [{ kind := .deposits, value := 3700000000 }] > 0
#guard wtDue [{ kind := .deposits, value := 3770928000 }] == 0 && wtDue [{ kind := .deposits, value := 3800000000 }] == 145360
-- the table in 2026 pesos: 250 UVT at 122.000 UVT, 1.420 UVT at 239.000 UVT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wtScale.tax {} (122000 * uvt) == 250 * uvt && wtScale.tax {} (239000 * uvt) == 1420 * uvt
-- 10.000.000.000 of deposits: 2026 below 2025 (thresholds up 5,17 %)
#guard wtDue [{ kind := .deposits, value := 10000000000 }] < CoGlobal.Property.wtDue [{ kind := .deposits, value := 10000000000 }]

end CoGlobal.Y2026.Property

-- B4 unit-scaled statute tests: begin (expected values: arithmetic on the band starts / rates printed in the law and the unit value fixed by the DIAN resolution / decreto supremo, both quoted; not the model's output)
-- provenance: statute (law/et/estatuto_tributario_pr012.txt: "ARTÍCULO 296-3 TARIFA ... >0 72.000 0,0% 0 > 72.000 122.000 0,5% (Base Gravable en UVT menos 72.000 UVT) x 0,5% > 122.000 239.000 1,0% (...) x 1,0% + 250 UVT >239.000 En adelante 1,5% (...) x 1,5% + 1.420 UVT PARÁGRAFO. La tarifa del uno coma cinco por ciento (1,5%) sólo aplicará de manera temporal durante los años 2023, 2024, 2025 y 2026", quoted; unit value law/dian_res_0238_2025.txt: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026", quoted): impuesto al patrimonio 2026 (the 1,5 % band still applies in 2026); band starts x 52,374; expected ticks (rate bp x amount) = band arithmetic at each start - 1 / = / + 1 and 10 % above the top start
#guard CoGlobal.Y2026.Property.wtScale.ticks 3770927999 == 0
#guard CoGlobal.Y2026.Property.wtScale.ticks 3770928000 == 0
#guard CoGlobal.Y2026.Property.wtScale.ticks 3770928001 == 50
#guard CoGlobal.Y2026.Property.wtScale.ticks 6389627999 == 130934999950
#guard CoGlobal.Y2026.Property.wtScale.ticks 6389628000 == 130935000000
#guard CoGlobal.Y2026.Property.wtScale.ticks 6389628001 == 130935000100
#guard CoGlobal.Y2026.Property.wtScale.ticks 12517385999 == 743710799900
#guard CoGlobal.Y2026.Property.wtScale.ticks 12517386000 == 743710800000
#guard CoGlobal.Y2026.Property.wtScale.ticks 12517386001 == 743710800150
#guard CoGlobal.Y2026.Property.wtScale.ticks 13769124600 == 931471590000
-- provenance: statute (same text: the printed tax at 122,000 UVT is 250 UVT = 13,093,500)
#guard CoGlobal.Y2026.Property.wtScale.ticks 6389628000 == 130935000000
-- provenance: statute (same text: the printed tax at 239,000 UVT is 1,420 UVT = 74,371,080)
#guard CoGlobal.Y2026.Property.wtScale.ticks 12517386000 == 743710800000
-- B4 unit-scaled statute tests: end
