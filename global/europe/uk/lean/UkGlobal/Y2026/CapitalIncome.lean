import UkGlobal.CapitalIncome
import UkGlobal.Y2026.PitLine
import UkGlobal.FamilyIds
import UkGlobal.ChargeIds

/-!
# United Kingdom 2026-27: income tax on `incomes[]` records, stacked on the 2026-27 PIT

Same structure as `UkGlobal.CapitalIncome` but stacked on the 2026-27 PIT (`pitOf26`). The dividend rates for
2026-27 are 10.75 % / 35.75 % / 39.35 % (FA 2026 s. 2); the dividend allowance is £500 (unchanged).
ITA 2007 s. 18 (savings income) and ITTOIA 2005 Part 3 / ss. 783BF-783BG (property income, £1,000 allowance) are
unchanged.
-/

namespace UkGlobal.Y2026.CapitalIncome
open TaxKernel TaxKernel.Global Lean UkGlobal.CapitalIncome

def chargesOf26 (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.incomes.isEmpty then [] else
  let divs := isum ((g.incomes.filter (fun i => i.kind == .dividend)).map (·.amount))
  let ints := isum ((g.incomes.filter (fun i => i.kind == .interest)).map (·.amount))
  let rent := isum ((g.incomes.filter (fun i => i.kind == .rent)).map (·.amount))
  -- ITTOIA 2005 s. 783BF-783BG: rent ≤ £1,000 is fully exempt; rent > £1,000 is stacked in full
  let rentBase := if rent ≤ propertyAllowance then 0 else rent
  let mk (name statute : String) (add : HouseholdAdd) (base : Int) (cid : Option ChargeId := none) : Option Charge :=
    if base ≤ 0 then none
    else some (flatCharge .pit name (stackedTax (Y2026.pitOf26 args) g.household add) (base := base)
                 (statute := statute) (chargeId := cid))
  (mk "Income tax on dividend income (stacked on the 1.x model)"
      "ITA 2007 s. 19; ITTOIA 2005 Part 4 Ch. 3; dividend rates 10.75/35.75/39.35% and £500 allowance (FA 2026 s. 2)"
      { dividends := divs } divs (some UkGlobal.ChargeIds.DividendIncomeStacked)).toList ++
  (mk "Income tax on savings income (interest, stacked on the 1.x model)"
      "ITA 2007 s. 18; ITTOIA 2005 Part 4 Ch. 2; rates and personal savings allowance of the 2026-27 PIT"
      { interest := ints } ints).toList ++
  (mk "Income tax on property income (stacked on the 1.x model; exempt when gross rent does not exceed £1,000)"
      "ITTOIA 2005 Part 3 and ss. 783BF-783BG (property income allowance £1,000); rates of the 2026-27 PIT"
      { rentalIncome := rentBase } rentBase (some UkGlobal.ChargeIds.PropertyIncomeStacked)).toList

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 capital income (incomes[] records, stacked on the 1.x model)", id := some UkGlobal.FamilyIds.fam1100CapitalIncomeIncomesRecordsStacke, covers := [],
     -- OWN2 2026-11-29: ITTOIA 2005 ss. 383 (1), 268: charged once; see UkGlobal.CapitalIncome.withTransfer.
     run := fun args g _ => UkGlobal.CapitalIncome.withTransfer (chargesOf26 args g) }]

end UkGlobal.Y2026.CapitalIncome
