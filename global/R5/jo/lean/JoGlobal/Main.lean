import JoGlobal.Model
import JoGlobal.Y2026.Model
import JoGlobal.HouseholdConcepts
import JoGlobal.MF
import JoGlobal.CxeConcepts
import JoGlobal.DividendRecipient
-- statutory corrections (cover/MF6): JoGlobal.MF.dated wraps JoGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain JoGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (JoGlobal.HouseholdConcepts.dated (JoGlobal.DividendRecipient.wrapD JoGlobal.MF.dated)) args
