import ArGlobal.Model
import ArGlobal.CxxConcepts
import ArGlobal.Y2026.Model
import ArGlobal.CxeConcepts
import ArGlobal.MF
import ArGlobal.HouseholdConcepts
import ArGlobal.Residence
-- statutory corrections (cover/MF): ArGlobal.MF.dated wraps ArGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (ArGlobal.HouseholdConcepts.dated (ArGlobal.CxxConcepts.wrap (ArGlobal.CxeConcepts.wrapD ArGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ArGlobal.model args
-- residence (G-gfr2b-AR, 2026-11-30): ArGlobal.Residence.dated is the outermost layer (beneficiario del exterior, LIG arts. 97, 102, 104)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ArGlobal.Residence.dated (ArGlobal.HouseholdConcepts.dated (ArGlobal.CxxConcepts.wrap (ArGlobal.CxeConcepts.wrapD ArGlobal.MF.dated)))) args
