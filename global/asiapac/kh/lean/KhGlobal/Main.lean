import KhGlobal.Model
import KhGlobal.CxxConcepts
import KhGlobal.Y2026.Model
import KhGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain KhGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (KhGlobal.HouseholdConcepts.dated (KhGlobal.CxxConcepts.wrap KhGlobal.dated)) args
