import GqGlobal.Model
import GqGlobal.Y2026.Model
import GqGlobal.MF
import GqGlobal.Owner
-- statutory corrections (cover/MF6): GqGlobal.MF.dated wraps GqGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GqGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain GqGlobal.Owner.dated args
