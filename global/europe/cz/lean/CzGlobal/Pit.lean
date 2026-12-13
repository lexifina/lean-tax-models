import CzTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys

/-! # Czechia: the 1.x `main` is custom (it prints its own line), so the PIT is `GlobalModel.ofLine` with the exe's own
per-line function (finding K2.0-1; DE pilot pattern). -/

namespace CzGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x exe's output line for one input line (its loop's body without the final `compress`). -/
def pitLine (args : List String) (j : Json) : Json :=
  let h := { _root_.parseHousehold j with oecd := args.contains "--oecd", june30 := args.contains "--june30", noSkolkovne := args.contains "--no-skolkovne" }
  _root_.resultJson h (CzTax.compute h)

def base : GlobalModel := GlobalModel.ofLine "CZ" "Czechia" "CZK" 2025 pitLine

def householdWithIncomeRecords (input : CanonGlobal) (household : HouseholdLine) : HouseholdLine :=
  let amount (kind : IncomeKind) := isum ((input.incomes.filter (·.kind == kind)).map (·.amount))
  let interest := amount .interest
  let dividends := amount .dividend
  let rent := amount .rent
  if interest == 0 && dividends == 0 && rent == 0 then household else
  { household with
    interest := household.interest + interest
    dividends := household.dividends + dividends
    rentalIncome := household.rentalIncome + rent
    raw := ((household.raw.setObjVal! TaxKernel.K.«interest».name (toJson (household.interest + interest))).setObjVal!
      TaxKernel.K.«dividends».name (toJson (household.dividends + dividends))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (household.rentalIncome + rent)) }

/-- The 1.x income tax of a household (for stacking). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (pitLine args c.raw)

end CzGlobal
