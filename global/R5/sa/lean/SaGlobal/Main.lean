import SaGlobal.Model
import SaGlobal.Y2026.Model
import SaGlobal.CxeConcepts
import SaGlobal.Residence

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SaGlobal.model args
-- residence (G-gfr2b-SA, 2026-11-30): SaGlobal.Residence.dated is the outermost layer (non-resident withholding, ITL art. 68, IR art. 63)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SaGlobal.Residence.dated (SaGlobal.CxeConcepts.wrapD SaGlobal.dated)) args
