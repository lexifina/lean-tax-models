import PeGlobal.SharedWiring
import PeGlobal.Model
import PeGlobal.CxxConcepts
import PeGlobal.Y2026.Model
import PeGlobal.CxeConcepts
import PeGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PeGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (PeGlobal.SharedWiring.dated (PeGlobal.CxxConcepts.wrap (PeGlobal.HouseholdConcepts.dated (PeGlobal.CxeConcepts.wrapD PeGlobal.dated)))) args
