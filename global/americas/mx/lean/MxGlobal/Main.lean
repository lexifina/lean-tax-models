import MxGlobal.Residence
import MxGlobal.SharedWiring
import MxGlobal.CdmxRun
import MxGlobal.Model
import MxGlobal.CxxConcepts
import MxGlobal.Y2026.Model
import MxGlobal.CxeConcepts
import MxGlobal.HouseholdConcepts
import MxGlobal.MF
import MxGlobal.OwnerLoans
-- statutory corrections (cover/MF): MxGlobal.MF.dated wraps MxGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (MxGlobal.HouseholdConcepts.dated (MxGlobal.CxxConcepts.wrap (MxGlobal.CxeConcepts.wrapD MxGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MxGlobal.model args
-- residence (G-gfr2-MX, 2026-11-30): MxGlobal.Residence.dated is the outermost layer (LISR Titulo V)
def main (args : List String) : IO UInt32 :=
  MxGlobal.CdmxRun.main legacyMain (MxGlobal.OwnerLoans.wrapDated MxGlobal.OwnerLoans.params MxGlobal.OwnerLoans.params26 (MxGlobal.Residence.dated (MxGlobal.SharedWiring.dated (MxGlobal.HouseholdConcepts.dated (MxGlobal.CxxConcepts.wrap (MxGlobal.CxeConcepts.wrapD MxGlobal.MF.dated)))))) args
