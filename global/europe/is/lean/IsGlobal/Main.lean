import IsGlobal.Model
import IsGlobal.SupplyTaxConcepts
import IsGlobal.ConsumptionTaxConcepts
import IsGlobal.CxxConcepts
import IsGlobal.Y2026.Model
import IsGlobal.MF
import IsGlobal.HouseholdConcepts
import IsGlobal.CxeConcepts
-- statutory corrections (cover/MF): IsGlobal.MF.dated wraps IsGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (IsGlobal.HouseholdConcepts.dated (IsGlobal.CxxConcepts.wrap (IsGlobal.CxeConcepts.wrapD IsGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `isglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain IsGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (IsGlobal.SupplyTaxConcepts.dated (IsGlobal.ConsumptionTaxConcepts.dated 2000000 true (IsGlobal.HouseholdConcepts.dated (IsGlobal.CxxConcepts.wrap (IsGlobal.CxeConcepts.wrapD IsGlobal.MF.dated))))) args
