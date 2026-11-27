import UkGlobal.CapitalIncome
import UkGlobal.Y2026.PitLine

/-!
# United Kingdom 2026-27: income tax on `incomes[]` records, stacked on the 2026-27 PIT

Same structure as `UkGlobal.CapitalIncome` but stacked on the 2026-27 PIT (`pitOf26`). The dividend rates for
2026-27 are 10.75 % / 35.75 % / 39.35 % (FA 2026; `UkGlobal.Y2026.PitLine`); the dividend allowance is £500
(unchanged from 2025-26 by FA 2026 s. 2(5)).  ITA 2007 s. 18 (savings income) and ITTOIA 2005 Part 3 (property
income) are also unchanged.
-/

namespace UkGlobal.Y2026.CapitalIncome
open TaxKernel TaxKernel.Global Lean

def chargesOf26 (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.incomes.isEmpty then [] else
  let divs := isum ((g.incomes.filter (fun i => i.kind == .dividend)).map (·.amount))
  let ints := isum ((g.incomes.filter (fun i => i.kind == .interest)).map (·.amount))
  let rent := isum ((g.incomes.filter (fun i => i.kind == .rent)).map (·.amount))
  let mk (name statute : String) (add : HouseholdAdd) (base : Int) : Option Charge :=
    if base ≤ 0 then none
    else some (flatCharge .pit name (stackedTax (Y2026.pitOf26 args) g.household add) (base := base)
                 (statute := statute))
  (mk "Income tax on dividend income (stacked on the 1.x model)"
      "ITA 2007 s. 19; ITTOIA 2005 Part 4 Ch. 3; dividend rates 10.75/35.75/39.35% and £500 allowance (FA 2026 s. 2)"
      { dividends := divs } divs).toList ++
  (mk "Income tax on savings income (interest, stacked on the 1.x model)"
      "ITA 2007 s. 18; ITTOIA 2005 Part 4 Ch. 2; rates and personal savings allowance of the 2026-27 PIT"
      { interest := ints } ints).toList ++
  (mk "Income tax on property income (stacked on the 1.x model)"
      "ITTOIA 2005 Part 3; rates of the 2026-27 PIT"
      { rentalIncome := rent } rent).toList

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 capital income (incomes[] records, stacked on the 1.x model)", covers := [],
     run := fun args g _ => chargesOf26 args g }]

end UkGlobal.Y2026.CapitalIncome
