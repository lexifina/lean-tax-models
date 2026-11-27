import FjGlobal.Model
import FjGlobal.Y2026.Model
import FjGlobal.MF
import FjGlobal.CxeConcepts
import FjGlobal.WageRecords
import FjGlobal.InterestSource
import FjGlobal.Dividends
import FjGlobal.MunicipalRates
import FjGlobal.VatScope
import FjGlobal.ExciseDetails
import FjGlobal.VehicleScope
import FjGlobal.StampScope
import FjGlobal.FnpfReporting
import FjGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): FjGlobal.MF.dated wraps FjGlobal.dated; further layers build on FjGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain FjGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain FjGlobal.FnpfReporting.legacyMain (FjGlobal.StampScope.dated (FjGlobal.VehicleScope.dated (FjGlobal.ExciseDetails.dated (FjGlobal.VatScope.dated (FjGlobal.MunicipalRates.dated (FjGlobal.Dividends.dated (FjGlobal.InterestSource.dated (FjGlobal.WageRecords.dated (FjGlobal.CxeConcepts.dated (FjGlobal.HouseholdConcepts.dated (FjGlobal.FnpfReporting.dated FjGlobal.MF.dated))))))))))) args
