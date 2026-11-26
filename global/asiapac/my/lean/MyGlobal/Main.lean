import MyGlobal.Model
import MyGlobal.EstablishmentRebate
import MyGlobal.CxxConcepts
import MyGlobal.Y2026.Model
import MyGlobal.CxeConcepts
import MyGlobal.MF
import MyGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): MyGlobal.MF.dated wraps MyGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (MyGlobal.HouseholdConcepts.dated (MyGlobal.CxxConcepts.wrap (MyGlobal.CxeConcepts.wrapD MyGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MyGlobal.model args
def modelWithEstablishmentRebate : TaxKernel.Global.DatedModel :=
  MyGlobal.EstablishmentRebate.dated (MyGlobal.HouseholdConcepts.dated (MyGlobal.CxxConcepts.wrap (MyGlobal.CxeConcepts.wrapD MyGlobal.MF.dated)))

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain modelWithEstablishmentRebate args
