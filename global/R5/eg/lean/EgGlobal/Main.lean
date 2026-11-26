import EgGlobal.Model
import EgGlobal.Y2026.Model
import EgGlobal.CxeConcepts
import EgGlobal.HouseholdConcepts
import EgGlobal.MF
-- statutory corrections (cover/MF): EgGlobal.MF.dated wraps EgGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (EgGlobal.HouseholdConcepts.dated (EgGlobal.CxeConcepts.wrapD EgGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain EgGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (EgGlobal.HouseholdConcepts.dated (EgGlobal.CxeConcepts.wrapD EgGlobal.MF.dated)) args
