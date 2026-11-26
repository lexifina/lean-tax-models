import CoGlobal.SharedWiring
import CoGlobal.Model
import CoGlobal.CxxConcepts
import CoGlobal.Y2026.Model
import CoGlobal.CxeConcepts
import CoGlobal.HouseholdConcepts
import CoGlobal.MF
import CoGlobal.IncomeCharacterConcepts
-- statutory corrections (cover/MF): CoGlobal.MF.dated wraps CoGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (CoGlobal.HouseholdConcepts.dated (CoGlobal.CxxConcepts.wrap (CoGlobal.CxeConcepts.wrapD CoGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CoGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (CoGlobal.IncomeCharacterConcepts.dated (CoGlobal.SharedWiring.dated (CoGlobal.HouseholdConcepts.dated (CoGlobal.CxxConcepts.wrap (CoGlobal.CxeConcepts.wrapD CoGlobal.MF.dated))))) args
