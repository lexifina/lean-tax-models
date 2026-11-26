import EsGlobal.Property

/-!
# ES 2026: IBI Madrid (4100) (y2026 S3)

Source: RESEARCH_ERRATA 2026-11-22: Ordenanza fiscal IBI Madrid as amended by Ordenanza 9/2025 (BOCM
26.12.2025): tipo general urbana 0,414 % from 1.1.2026 (2025: 0,428 %). Art. 3.2 (cuota of 6 euros or less exempt) and
the rest of the 2025 rule as in the 2025 model.
-/

namespace EsGlobal.Y2026.Property
open TaxKernel TaxKernel.Global EsGlobal.Property

def ibiMadrid26 (vc : Int) : Int :=
  let c := divR .down (pos vc * 414) 100000
  if c ≤ 6 then 0 else c

def ibiCharges26 (as : List Asset) : List Charge :=
  (as.zipIdx.filter fun (a, _) => a.kind.isRealEstate).map fun (a, i) =>
    charge .propertyRecurrent "Impuesto sobre Bienes Inmuebles (Madrid)" a.statutoryValue (fun v => v) (fun v => ibiMadrid26 v)
      (event := s!"asset {i + 1}") (level := .local)
      (statute := "TRLRHL arts. 65, 71; Ordenanza Fiscal IBI Madrid arts. 3.2, 8.2 (Ordenanza 9/2025, BOCM 26.12.2025: 0,414 %)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 IBI (Madrid)", covers := [.propertyRecurrent],
     run := fun args g prev => ibiCharges26 g.assets }]

#guard ibiMadrid26 200000 == 828
#guard ibiMadrid 200000 == 856
#guard ibiMadrid26 1500 == 0
#guard ibiMadrid26 2000 == 8

end EsGlobal.Y2026.Property
