import ZwGlobal.Model
import ZwGlobal.Y2026.Model
import ZwGlobal.MF
import ZwGlobal.HouseholdConcepts
import ZwGlobal.Pension
import ZwGlobal.Stamp
import ZwGlobal.Gaming
import ZwGlobal.VehicleLicence
import ZwGlobal.PayrollScope
import ZwGlobal.DisposalScope
import ZwGlobal.InterestScope
-- statutory corrections (cover/MF): ZwGlobal.MF.dated wraps ZwGlobal.dated; further layers build on ZwGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ZwGlobal.model args
def main (args : List String) : IO UInt32 :=
  let dated := ZwGlobal.DisposalScope.dated (ZwGlobal.PayrollScope.dated (ZwGlobal.VehicleLicence.dated
    (ZwGlobal.Gaming.dated (ZwGlobal.Stamp.dated (ZwGlobal.Pension.dated ZwGlobal.MF.dated)))))
  TaxKernel.Global.datedMain legacyMain (ZwGlobal.HouseholdConcepts.dated (ZwGlobal.InterestScope.dated dated)) args
