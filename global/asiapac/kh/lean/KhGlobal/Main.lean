import KhGlobal.Model
import KhGlobal.CxxConcepts
import KhGlobal.Y2026.Model
import KhGlobal.HouseholdConcepts
import KhGlobal.Resource
import KhGlobal.Minimum
import KhGlobal.BankInterest
import KhGlobal.Rental
import KhGlobal.PrivateReceipts
import KhGlobal.SalaryScope
import KhGlobal.HealthRisk
import KhGlobal.Housing
import KhGlobal.Education
import KhGlobal.Insurance

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain KhGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (KhGlobal.Insurance.wrap (KhGlobal.Education.wrap (KhGlobal.Housing.wrap (KhGlobal.HealthRisk.wrap (KhGlobal.SalaryScope.wrap (KhGlobal.PrivateReceipts.wrap (KhGlobal.Rental.wrap (KhGlobal.BankInterest.wrap (KhGlobal.Minimum.wrap (KhGlobal.Resource.wrap (KhGlobal.HouseholdConcepts.dated (KhGlobal.CxxConcepts.wrap KhGlobal.dated)))))))))))) args
