import SbGlobal.Model
import SbGlobal.Y2026.Model
import SbGlobal.HouseholdConcepts
import SbGlobal.MF
import SbGlobal.AssetTreatmentConcepts
-- statutory corrections (cover/MF6): SbGlobal.MF.dated wraps SbGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SbGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SbGlobal.AssetTreatmentConcepts.dated (SbGlobal.HouseholdConcepts.dated SbGlobal.MF.dated)) args
