import PaGlobal.Model
import PaGlobal.Y2026.Model
import PaGlobal.MF
import PaGlobal.HouseholdConcepts
import PaGlobal.OwnerNotes
-- statutory corrections (cover/MF): PaGlobal.MF.dated wraps PaGlobal.dated; further layers build on PaGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PaGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (PaGlobal.OwnerNotes.dated (PaGlobal.HouseholdConcepts.dated PaGlobal.MF.dated)) args
