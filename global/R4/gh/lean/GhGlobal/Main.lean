import GhGlobal.Model
import GhGlobal.Y2026.Model
import GhGlobal.Cover
import GhGlobal.CxeConcepts
import GhGlobal.MF
import GhGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): GhGlobal.MF.dated wraps GhGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (GhGlobal.HouseholdConcepts.dated (GhGlobal.CxeConcepts.wrapD GhGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GhGlobal.model args
-- optional statutory inputs: GhGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (GhGlobal.HouseholdConcepts.dated (GhGlobal.CxeConcepts.wrapD GhGlobal.MF.dated)) args
