import AzGlobal.Model
import AzGlobal.Y2026.Model
import AzGlobal.HouseholdConcepts
import AzGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain AzGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (AzGlobal.HouseholdConcepts.dated (AzGlobal.CxeConcepts.wrapD AzGlobal.dated)) args
