import SrGlobal.Model
import SrGlobal.SupplyTaxConcepts
import SrGlobal.ConsumptionTaxConcepts
import SrGlobal.Y2026.Model
import SrGlobal.MF
-- statutory corrections (cover/MF): SrGlobal.MF.dated wraps SrGlobal.dated; further layers build on SrGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SrGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SrGlobal.SupplyTaxConcepts.dated (SrGlobal.ConsumptionTaxConcepts.dated 1000000 true SrGlobal.MF.dated)) args
