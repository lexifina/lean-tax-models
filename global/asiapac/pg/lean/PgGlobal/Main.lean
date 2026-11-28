import PgGlobal.Model
import PgGlobal.Y2026.Model
import PgGlobal.HouseholdConcepts
import PgGlobal.MF
import PgGlobal.AnnualIncome
-- statutory corrections (cover/MF6): PgGlobal.MF.dated wraps PgGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PgGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (PgGlobal.HouseholdConcepts.dated (PgGlobal.AnnualIncome.dated PgGlobal.MF.dated)) args
