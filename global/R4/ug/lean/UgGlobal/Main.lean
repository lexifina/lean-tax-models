import UgGlobal.Model
import UgGlobal.Y2026.Model
import UgGlobal.Periods
import UgGlobal.MF
import UgGlobal.HouseholdConcepts
import UgGlobal.NssfEligibility
-- statutory corrections (cover/MF): UgGlobal.MF.dated wraps UgGlobal.dated; further layers build on UgGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain UgGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.periodMain UgGlobal.NssfEligibility.legacyMain
    (UgGlobal.HouseholdConcepts.dated (UgGlobal.NssfEligibility.dated UgGlobal.MF.dated)) UgGlobal.periods args
