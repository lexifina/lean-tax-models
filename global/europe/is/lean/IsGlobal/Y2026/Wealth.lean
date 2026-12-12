import IsGlobal.Wealth
import TaxKernel.WellFormed

/-! Iceland 2026: 4300 erfðafjárskattur (builder 5, errata reviewer L3 is 12, A). Lög nr. 14/2004, 4. gr.: the untaxed
first part is indexed each 1 January: 6 789 790 kr. for estates of 2026 (island.is, Skattfrelsismörk: "1. janúar 2026
til 31. desember 2026 6.789.790 kr."); rate 10 % and the spouse exemption unchanged. -/
namespace IsGlobal.Y2026.Wealth
open TaxKernel TaxKernel.Global IsGlobal.Wealth

def p6erfd26 : InheritanceTax :=
  { p6erfd with classes := p6erfd.classes.map fun c => { c with allowance := 6789790 } }

-- provenance: property (well-formedness of the parameter record)
theorem p6erfd26_valid : TaxKernel.Global.InheritanceTax.wf p6erfd26 = true := by decide

def families : List Family :=
  [{ name := "4300 Erfðafjárskattur", covers := [.estate],
     run := fun _ g _ =>
       p6erfd26.charges g.transfers "lög nr. 14/2004 um erfðafjárskatt (10 %; first ISK 6 789 790 untaxed in 2026, island.is skattfrelsismörk; spouse exempt)" }]

-- guards: the allowance moved (6 498 129 -> 6 789 790), the rate did not
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6erfd26.classes.map (·.allowance) == [6789790]
#guard p6erfd.classes.map (·.allowance) == [6498129]

end IsGlobal.Y2026.Wealth
