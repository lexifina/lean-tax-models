import UkGlobal.Model
import UkGlobal.AugmentedProfits
import UkGlobal.ConsumptionTaxConcepts
import UkGlobal.CxxConcepts
import UkGlobal.Y2026.Model
import UkGlobal.Periods
import UkGlobal.CoverModel
import UkGlobal.HouseholdConcepts
import UkGlobal.CxeConcepts
import UkGlobal.MF
import UkGlobal.AssetTreatmentConcepts
-- statutory corrections (cover/MF): UkGlobal.MF.dated wraps UkGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (UkGlobal.HouseholdConcepts.dated (UkGlobal.CxxConcepts.wrap (UkGlobal.CxeConcepts.wrapD UkGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain (fun a => do legacyMain a; pure 0) UkGlobal.model args
/-- `ukglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.10 dated model (2025, 2026). -/
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.gainsMain (fun a => do legacyMain a; pure 0) (UkGlobal.AugmentedProfits.dated (UkGlobal.AssetTreatmentConcepts.dated (UkGlobal.ConsumptionTaxConcepts.dated 90000 true (UkGlobal.HouseholdConcepts.dated (UkGlobal.CxxConcepts.wrap (UkGlobal.CxeConcepts.wrapD UkGlobal.MF.dated)))))) UkGlobal.periods UkGlobal.headings UkGlobal.gains args
