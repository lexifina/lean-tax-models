import CoGlobal.Pit
import TaxKernel.WellFormed
import CoGlobal.FamilyIds

/-!
# Colombia 2025: impuesto al patrimonio (4200); inheritances grade C

Source: Estatuto Tributario (Secretaría del Senado consolidation updated 15 Nov 2026, local copy
`co/law/et/estatuto_tributario_pr012.txt`), Libro I Título II-A as added by Ley 2277 de 2022 arts. 35-39:
* **Art. 292-3 (1)**: subject: "Las personas naturales y las sucesiones ilíquidas, contribuyentes del impuesto sobre la
  renta" (numeral 6, companies, applies "Para la vigencia 2026" only: no company charge in 2025).
* **Art. 294-3**: the tax arises on wealth held on 1 January "cuyo valor sea igual o superior a setenta y dos mil
  (72.000) UVT"; patrimonio = patrimonio líquido (gross wealth less debts).
* **Art. 295-3**: base = gross wealth less debts on 1 January; "En el caso de las personas naturales, se excluyen las
  primeras doce mil (12.000) UVT del valor patrimonial de su casa o apartamento de habitación".
* **Art. 296-3**: table: 0 % to 72.000 UVT; 0,5 % to 122.000; 1,0 % to 239.000 (+250 UVT); 1,5 % above (+1.420 UVT);
  "La tarifa del uno coma cinco por ciento (1,5%) sólo aplicará de manera temporal durante los años 2023, 2024, 2025 y
  2026".
UVT 2025 = 49.799 (the 1.x model's `CoTax.uvt`). The entry test reads the net wealth before the home exclusion, the
table the base after it. Assets at the given (statutory where given) values; the special valuation rules of art. 295-3
par. 3 (unlisted shares, trusts) are not applied. The household's wealth is taxed as one person's (no split between
spouses: each spouse is a separate taxpayer; flagged).
-/

namespace CoGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon CoGlobal

def uvt : Int := CoTax.uvt

def wtScale : Schedule := Schedule.ofList [(0, 0), (72000 * uvt, 50), (122000 * uvt, 100), (239000 * uvt, 150)]

-- provenance: property (well-formedness of the parameter record)
theorem wtScale_valid : TaxKernel.Schedule.wf wtScale = true := by decide

/-- patrimonio líquido (art. 294-3) and the base after the home exclusion (art. 295-3). -/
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
        (event := "1 January 2025") (statute := "ET arts. 292-3, 294-3 (72.000 UVT), 295-3 (home 12.000 UVT), 296-3 (0.5/1/1.5 %)")] }

def families : List Family := [wealthF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (!g.assets.isEmpty && g.entity != .company) "impuesto al patrimonio on the household's assets as one taxpayer's (spouses not split); special valuation rules of ET art. 295-3 par. 3 not applied"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uvt == 49799
#guard wtDue [{ kind := .home, value := 1000000000 }] == 0
#guard wtDue [{ kind := .deposits, value := 10000000000 }] == wtScale.tax {} 10000000000
#guard wtScale.tax {} (122000 * uvt) == 250 * uvt
#guard wtScale.tax {} (239000 * uvt) == 1420 * uvt

end CoGlobal.Property

-- B4 unit-scaled statute tests: begin (expected values: arithmetic on the band starts / rates printed in the law and the unit value fixed by the DIAN resolution / decreto supremo, both quoted; not the model's output)
-- provenance: statute (law/et/estatuto_tributario_pr012.txt: "ARTÍCULO 296-3 TARIFA ... >0 72.000 0,0% 0 > 72.000 122.000 0,5% (Base Gravable en UVT menos 72.000 UVT) x 0,5% > 122.000 239.000 1,0% (...) x 1,0% + 250 UVT >239.000 En adelante 1,5% (...) x 1,5% + 1.420 UVT PARÁGRAFO. La tarifa del uno coma cinco por ciento (1,5%) sólo aplicará de manera temporal durante los años 2023, 2024, 2025 y 2026", quoted; unit value law/dian_res_0193_2024.txt: "Fijar en cuarenta y nueve mil setecientos noventa y nueve pesos ($49.799) el valor de la Unidad de Valor Tributario (UVT) que regirá durante el año 2025", quoted): impuesto al patrimonio 2025; band starts x 49,799; expected ticks (rate bp x amount) = band arithmetic at each start - 1 / = / + 1 and 10 % above the top start
#guard CoGlobal.Property.wtScale.ticks 3585527999 == 0
#guard CoGlobal.Property.wtScale.ticks 3585528000 == 0
#guard CoGlobal.Property.wtScale.ticks 3585528001 == 50
#guard CoGlobal.Property.wtScale.ticks 6075477999 == 124497499950
#guard CoGlobal.Property.wtScale.ticks 6075478000 == 124497500000
#guard CoGlobal.Property.wtScale.ticks 6075478001 == 124497500100
#guard CoGlobal.Property.wtScale.ticks 11901960999 == 707145799900
#guard CoGlobal.Property.wtScale.ticks 11901961000 == 707145800000
#guard CoGlobal.Property.wtScale.ticks 11901961001 == 707145800150
#guard CoGlobal.Property.wtScale.ticks 13092157100 == 885675215000
-- provenance: statute (same text: the printed tax at 122,000 UVT is 250 UVT = 12,449,750)
#guard CoGlobal.Property.wtScale.ticks 6075478000 == 124497500000
-- provenance: statute (same text: the printed tax at 239,000 UVT is 1,420 UVT = 70,714,580)
#guard CoGlobal.Property.wtScale.ticks 11901961000 == 707145800000
-- B4 unit-scaled statute tests: end
