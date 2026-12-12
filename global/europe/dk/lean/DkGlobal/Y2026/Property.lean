import DkGlobal.Property
import TaxKernel.WellFormed

/-!
# DK 2026: ejendomsværdiskat (4100) (builder 2, y2026 S3)

Source: research `y2026/research/dk.json` entry 12 (SKM ejendomsskatteloven table 2026, official): 5,1 / 14 promille,
"progressionsgrænse 9 007 000 kr.", beskatningsgrundlag 80 pct. The research marks the entry unchanged, but the 2025
model applies 9 200 000 kr. (§ 22, stk. 2, 2024 level; stk. 3-4: adjusted every second year by the index first computed
for income year 2026): the 2026 threshold is the adjusted one (builder 2 reading, BUILD_PROGRESS.md).
-/

namespace DkGlobal.Y2026.Property
open TaxKernel TaxKernel.Global DkGlobal.Property

def evs26 : PropertyTax := { p6dkEvs with sched := Schedule.ofList [(0, 51), (9007000, 140)] }

-- provenance: property (well-formedness of the parameter record)
theorem evs26_valid : TaxKernel.Global.PropertyTax.wf evs26 = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 Ejendomsværdiskat", covers := [.propertyRecurrent],
     run := fun args g prev =>
       evs26.charges g.assets "Ejendomsskatteloven (lov nr. 678 af 3. juni 2023) § 3, § 13 stk. 2, § 22 stk. 2-4; progressionsgrænse 9 007 000 kr. (SKM 2026)" (level := .central) }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evs26.amount { kind := .home, value := 3000000 } == 12240
#guard evs26.amount { kind := .home, value := 15000000 } == 87837
#guard p6dkEvs.amount { kind := .home, value := 15000000 } == 86120

end DkGlobal.Y2026.Property
