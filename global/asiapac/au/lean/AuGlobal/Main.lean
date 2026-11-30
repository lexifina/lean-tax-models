import AuGlobal.Residence
import AuGlobal.PreCGTCompanyShare
import AuGlobal.ExitTreatment
import AuGlobal.ShareTreatment
import AuGlobal.Model
import AuGlobal.SupplyTaxConcepts
import AuGlobal.ConsumptionTaxConcepts
import AuGlobal.CxxConcepts
import AuGlobal.Y2026.Model
import AuGlobal.Periods
import AuGlobal.Cover
import AuGlobal.HouseholdConcepts
import AuGlobal.CxeConcepts
import AuGlobal.MF
import AuGlobal.ExciseConcepts
import AuGlobal.AssetTreatmentConcepts
import AuGlobal.OwnerLoans
-- statutory corrections (cover/MF): AuGlobal.MF.dated wraps AuGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (AuGlobal.HouseholdConcepts.dated (AuGlobal.CxxConcepts.wrap (AuGlobal.CxeConcepts.wrapD AuGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain (fun a => do legacyMain a; pure 0) AuGlobal.model args
-- optional statutory inputs: AuGlobal.Cover (keys absent by default)
-- residence (G-gfr2-AU, 2026-11-30): AuGlobal.Residence.dated is the outermost layer (foreign resident individual)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.gainsMain (fun a => do legacyMain a; pure 0) (AuGlobal.Residence.dated (AuGlobal.OwnerLoans.wrapDated AuGlobal.OwnerLoans.params AuGlobal.OwnerLoans.params26 (AuGlobal.PreCGTCompanyShare.dated (AuGlobal.ExitTreatment.dated (AuGlobal.ShareTreatment.dated (AuGlobal.AssetTreatmentConcepts.dated (AuGlobal.ExciseConcepts.dated (AuGlobal.SupplyTaxConcepts.dated (AuGlobal.ConsumptionTaxConcepts.dated 75000 true (AuGlobal.HouseholdConcepts.dated (AuGlobal.CxxConcepts.wrap (AuGlobal.CxeConcepts.wrapD AuGlobal.MF.dated)))))))))))) AuGlobal.periods AuGlobal.headings AuGlobal.gains args
