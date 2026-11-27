import CgGlobal.Model
import CgGlobal.Y2026.Model
import CgGlobal.SecuritiesIncome
import CgGlobal.Salary
import CgGlobal.Payroll
import CgGlobal.WithholdingScope
import CgGlobal.CorporateRules

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CgGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain (TaxKernel.worldMain CgGlobal.Salary.country25)
    (CgGlobal.CorporateRules.dated (CgGlobal.WithholdingScope.dated (CgGlobal.Payroll.dated (CgGlobal.Salary.dated (CgGlobal.SecuritiesIncome.dated CgGlobal.dated))))) args
