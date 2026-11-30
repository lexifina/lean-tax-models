import UyGlobal.ShareElection
import UyGlobal.Model
import UyGlobal.Y2026.Model
import UyGlobal.HouseholdConcepts
import UyGlobal.MF
import UyGlobal.Residence
import UyGlobal.CxeConcepts
-- statutory corrections (cover/MF6): UyGlobal.MF.dated wraps UyGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain UyGlobal.model args
-- residence (G-gfr2c-UY, 2026-11-30): UyGlobal.Residence.dated is the outermost layer (non-resident individual: IRNR 12 % on wages, Título 8 arts. 13, 18)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (UyGlobal.Residence.dated (UyGlobal.ShareElection.dated (UyGlobal.CxeConcepts.wrapD (UyGlobal.HouseholdConcepts.dated UyGlobal.MF.dated)))) args
