import GtGlobal.Model
import GtGlobal.Y2026.Model
import GtGlobal.HouseholdConcepts
import GtGlobal.CxeConcepts
import GtGlobal.Residence

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GtGlobal.model args
-- residence (G-gfr2c-GT, 2026-11-30): GtGlobal.Residence.dated is the outermost layer (non-resident: Decreto 10-2012 Libro I arts. 103-105)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (GtGlobal.Residence.dated (GtGlobal.HouseholdConcepts.dated (GtGlobal.CxeConcepts.wrapD GtGlobal.dated))) args
