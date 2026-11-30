import EcGlobal.ShareIncome
import EcGlobal.Model
import EcGlobal.Y2026.Model
import EcGlobal.HouseholdConcepts
import EcGlobal.CxeConcepts
import EcGlobal.Residence

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain EcGlobal.model args
-- residence (G-gfr2c-EC, 2026-11-30): EcGlobal.Residence.dated is the outermost layer (non-resident: LRTI arts. 36 b), 39, 39.2)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (EcGlobal.Residence.dated (EcGlobal.ShareIncome.dated (EcGlobal.CxeConcepts.wrapD (EcGlobal.HouseholdConcepts.dated EcGlobal.dated)))) args
