import CuGlobal.Pit
import CuGlobal.VehicleSales
import CuGlobal.CashPrizes
import CuGlobal.BankSavings

/-!
# Cuba: additional household income and personal disposals

Occasional resident motor-vehicle sales and cash prizes use Ley113arts41-45 through their scoped families.
Cuban-bank savings interest is excluded under Ley113art18(i) when its source facts are established.
Other additional personal income/disposals remain explicitly uncomputed: CuTax.out computes
wages and their employee contributions only, not amounts routed into unused capital fields.
Sources and scope: CU-12 through CU-15, CAPITAL_FOLLOWUP, SOURCES.json.
-/

namespace CuGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon CuGlobal

/-- Compatibility family identity; scoped sales/prizes and the evidenced bank-savings exclusion. -/
def capF : Family :=
  { name := "1100 capital income and gains stacked on the 1.x model", covers := [],
    run := fun _ g _ => VehicleSales.charges g ++ CashPrizes.charges g ++ BankSavings.charges g }

def families : List Family := [capF]
def absent : List Absent := []
def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (g.incomes.zipIdx.flatMap fun (i, n) =>
    if CashPrizes.isCashPrize i (CashPrizes.rawIncome g n) then CashPrizes.unsupportedIncome g i n
    else if BankSavings.candidate i (BankSavings.rawIncome g n) then BankSavings.unsupportedIncome g i n
    else if i.amount == 0 && i.withheld == 0 then []
    else [s!"1100 income {n + 1} ({i.kind.name}): additional personal-income treatment not modelled; no tax amount computed"])
  ++ (g.disposals.zipIdx.flatMap fun (d, n) =>
    if d.kind == .vehicle then VehicleSales.unsupportedDisposal g d n
    else if d.proceeds == 0 && d.cost == 0 && d.costs == 0 then []
    else [s!"1100 disposal {n + 1}: personal-income treatment of proceeds/gain/loss not modelled; no tax amount computed"])

example (args : List String) (c : Canon) : capF.run args (CanonGlobal.ofCanon c) [] = [] := rfl

end CuGlobal.Capital
