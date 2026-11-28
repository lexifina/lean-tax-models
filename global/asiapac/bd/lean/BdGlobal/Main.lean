import BdGlobal.HistoricalBankIncome
import BdGlobal.ListedShareIncome
import BdGlobal.Model
import BdGlobal.Y2026.Model
import BdGlobal.Periods
import BdGlobal.HouseholdConcepts
import BdGlobal.MF
import BdGlobal.Environment
-- statutory corrections (cover/MF6): BdGlobal.MF.dated wraps BdGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BdGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.headingMain legacyMain (BdGlobal.HistoricalBankIncome.dated (BdGlobal.ListedShareIncome.dated (BdGlobal.HouseholdConcepts.dated (BdGlobal.Environment.dated BdGlobal.MF.dated)))) (BdGlobal.HistoricalBankIncome.periods BdGlobal.periods) BdGlobal.headings args
