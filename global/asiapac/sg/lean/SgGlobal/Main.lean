import SgGlobal.Model
import SgGlobal.Residence
import SgGlobal.SupplyTaxConcepts
import SgGlobal.ConsumptionTaxConcepts
import SgGlobal.CxxConcepts
import SgGlobal.Y2026.Model
import SgGlobal.Cover
import SgGlobal.CxeConcepts
import SgGlobal.MF
import SgGlobal.HouseholdConcepts
import SgGlobal.ExciseConcepts
import SgGlobal.PensionDisclosure
import SgGlobal.TobaccoBoundaryDisclosure
-- statutory corrections (cover/MF): SgGlobal.MF.dated wraps SgGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (SgGlobal.HouseholdConcepts.dated (SgGlobal.CxxConcepts.wrap (SgGlobal.CxeConcepts.wrapD SgGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SgGlobal.model args
-- optional statutory inputs: SgGlobal.Cover (keys absent by default)
-- residence (G-gfr2b-SG, 2026-11-30): SgGlobal.Residence.dated is the outermost layer (non-resident individual, ITA 1947 ss. 40B, 43 (1) (b))
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SgGlobal.Residence.dated (SgGlobal.TobaccoBoundaryDisclosure.dated (SgGlobal.PensionDisclosure.dated (SgGlobal.ExciseConcepts.dated (SgGlobal.SupplyTaxConcepts.dated (SgGlobal.ConsumptionTaxConcepts.dated 1000000 true (SgGlobal.HouseholdConcepts.dated (SgGlobal.CxxConcepts.wrap (SgGlobal.CxeConcepts.wrapD SgGlobal.MF.dated))))))))) args
