import AeGlobal.Model
import AeGlobal.Y2026.Model
import AeGlobal.Cover
import AeGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain AeGlobal.model args
-- optional statutory inputs: AeGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (AeGlobal.CxeConcepts.wrapD AeGlobal.Cover.dated) args
