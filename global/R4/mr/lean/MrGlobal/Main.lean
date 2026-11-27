import MrGlobal.Model
import MrGlobal.Y2026.Model
import MrGlobal.MF
import MrGlobal.ME1Minimum
import MrGlobal.Registration
import MrGlobal.Rent
import MrGlobal.Apprenticeship
import MrGlobal.DividendScope
-- statutory corrections (cover/MF): MrGlobal.MF.dated wraps MrGlobal.dated; further layers build on MrGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MrGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain
    (MrGlobal.DividendScope.withDatedDividendScope (MrGlobal.Apprenticeship.withDatedApprenticeship (MrGlobal.Rent.withDatedRent
      (MrGlobal.Registration.withDatedRegistration (MrGlobal.withDatedFonciereRounding MrGlobal.ME1Minimum.dated))))) args
