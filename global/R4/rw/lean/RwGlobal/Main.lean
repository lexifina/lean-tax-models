import RwGlobal.Model
import RwGlobal.Y2026.Model
import RwGlobal.MF
import RwGlobal.HouseholdConcepts
import RwGlobal.Rental
import RwGlobal.Professional
import RwGlobal.Payroll
import RwGlobal.Turnover
-- statutory corrections (cover/MF): RwGlobal.MF.dated wraps RwGlobal.dated; further layers build on RwGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain RwGlobal.model args
def main (args : List String) : IO UInt32 :=
  RwGlobal.Professional.mainWithResources legacyMain (RwGlobal.Rental.dated (RwGlobal.HouseholdConcepts.dated (RwGlobal.Professional.dated (RwGlobal.Payroll.dated (RwGlobal.Turnover.dated (RwGlobal.MedicalVat.datedInputs RwGlobal.MF.dated)))))) args
