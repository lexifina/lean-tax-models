import DoGlobal.Model
import DoGlobal.Y2026.Model
import DoGlobal.MF
import DoGlobal.Residence
import DoGlobal.HouseholdConcepts
import DoGlobal.CxeConcepts
-- statutory corrections (cover/MF): DoGlobal.MF.dated wraps DoGlobal.dated; further layers build on DoGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain DoGlobal.model args
-- residence (G-gfr2c-DO, 2026-11-30): DoGlobal.Residence.dated is the outermost layer (non-resident individual, Código Tributario arts. 305, 306, 308)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (DoGlobal.Residence.dated (DoGlobal.CxeConcepts.wrapD (DoGlobal.HouseholdConcepts.dated DoGlobal.MF.dated))) args
