import InGlobal.Clubbing
import InGlobal.Residence
import InGlobal.Model
import InGlobal.CxxConcepts
import InGlobal.Y2026.Model
import InGlobal.Periods
import InGlobal.Cover
import InGlobal.HouseholdConcepts
import InGlobal.CxeConcepts
import InGlobal.MF
import InGlobal.PropertyRun
import InGlobal.OwnerLoans
-- statutory corrections (cover/MF): InGlobal.MF.dated wraps InGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (InGlobal.HouseholdConcepts.dated (InGlobal.CxxConcepts.wrap (InGlobal.CxeConcepts.wrapD InGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain InGlobal.model args
-- optional statutory inputs: InGlobal.Cover (keys absent by default)
-- residence (G-gfr2-IN, 2026-11-30): InGlobal.Residence.dated is the outermost layer (non-resident, Income-tax Act 2025 ss. 156, 207)
def main (args : List String) : IO UInt32 :=
  InGlobal.PropertyRun.main legacyMain (InGlobal.Clubbing.dated (InGlobal.OwnerLoans.wrapDated InGlobal.OwnerLoans.params InGlobal.OwnerLoans.params26 (InGlobal.Residence.dated (InGlobal.HouseholdConcepts.dated (InGlobal.CxxConcepts.wrap (InGlobal.CxeConcepts.wrapD InGlobal.MF.dated)))))) InGlobal.periods args
