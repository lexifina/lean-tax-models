import UkGlobal.Capital
import UkGlobal.Y2026.PitLine

/-!
# United Kingdom 2026-27: 1100 CGT on disposals, stacked on the 2026-27 PIT

TCGA 1992 ss. 1H (18 % / 24 %), 222-223 and the annual exempt amount (£3,000) are not amended by FA 2026 (research
contents and ss. 1-4, 9, 11, 12, 65, 89-92, 97 read). The stack is the 2026-27 PIT
(`pitOf26`: bands frozen, dividend rates 10.75 % / 35.75 %), so the family is rewritten, not reused.
-/

namespace UkGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global UkGlobal.Capital

def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  let x := gains g.disposals
  [charge .pit "Capital gains tax (disposals, stacked on the 2026-27 PIT)" (isum (g.disposals.map (·.gain))) (fun _ => x)
     (fun _ => stackedTax (Y2026.pitOf26 args) g.household { capitalGains := x }) (event := "disposals")
     (statute := "TCGA 1992 ss. 1H, 222-223 (not amended by FA 2026); rates, bands and annual exempt amount of the 2026-27 PIT")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 CGT on disposals", covers := [],
     run := fun args g prev => charges args g }]

end UkGlobal.Y2026.Capital
