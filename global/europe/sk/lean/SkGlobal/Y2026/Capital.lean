import SkGlobal.Capital
import SkGlobal.Y2026.PitLine

/-!
# SK 2026: gains stacked on the 2026 income tax (builder 5, errata reviewer L sk 0, 1)

ZDP 595/2003 § 8, § 9 ods. 1 písm. a), i), k) unchanged for 2026 (slovakia-law, reviewer L); the gains enter the § 15 scale,
which from 1.1.2026 is 19 % to 154,8 x ŽM, 25 % to 212,4 x, 30 % to 264 x, 35 % above (was 19/25 % at 176,8 x). The 2025
family priced the gains on the 2025 PIT, so the family is rebuilt on `pitLine26` (PATTERN: families built by a stack are
replaced, never `.same`).
-/

namespace SkGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global SkGlobal.Capital

def stack26 : List StackRule :=
  p10skStack.map fun r => { r with statute := r.statute ++ "; 2026: § 15 scale 19/25/30/35 % (slovakia-law version 1. 1. 2026), § 8-9 unchanged" }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 gains stacked on the 1.x income tax (pass 10)", covers := [.pit],
     run := fun args g prev => stackCharges (fun a c => SkGlobal.Y2026.pitLine26 a c.raw) SkGlobal.base.route stack26 args g }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stack26.length == 3
#guard (stack26.map (·.gainKinds)) == (p10skStack.map (·.gainKinds))

end SkGlobal.Y2026.Capital
