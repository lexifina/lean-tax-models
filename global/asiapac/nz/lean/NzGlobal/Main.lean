import NzGlobal.EmploymentBenefits
import NzGlobal.SupplyTaxConcepts
import NzGlobal.ConsumptionTaxConcepts
import NzGlobal.Model
import NzGlobal.CxxConcepts
import NzGlobal.Y2026.Model
import NzGlobal.Periods
import NzGlobal.Cover
import NzGlobal.CxeConcepts
import NzGlobal.HouseholdConcepts
import NzGlobal.MF
import NzGlobal.ExciseConcepts
-- statutory corrections (cover/MF): NzGlobal.MF.dated wraps NzGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (NzGlobal.HouseholdConcepts.dated (NzGlobal.CxxConcepts.wrap (NzGlobal.CxeConcepts.wrapD NzGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain NzGlobal.model args
-- optional statutory inputs: NzGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.gainsMain legacyMain (NzGlobal.ExciseConcepts.dated (NzGlobal.SupplyTaxConcepts.dated (NzGlobal.ConsumptionTaxConcepts.dated 60000 true (NzGlobal.EmploymentBenefits.dated (NzGlobal.HouseholdConcepts.dated (NzGlobal.CxxConcepts.wrap (NzGlobal.CxeConcepts.wrapD NzGlobal.MF.dated))))))) NzGlobal.periods [] NzGlobal.gains args
