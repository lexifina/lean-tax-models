import AdGlobal.Model
import AdGlobal.Y2026.Model
import AdGlobal.HouseholdConcepts
import AdGlobal.MF
import AdGlobal.PensionSocial
import AdGlobal.VehicleOwnership
import AdGlobal.Itp
import AdGlobal.CommunalRent
-- statutory corrections (cover/MF6): AdGlobal.MF.dated wraps AdGlobal.dated; concept layers build on it (MF3 order)

/-- `adglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain AdGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (AdGlobal.HouseholdConcepts.dated (AdGlobal.CommunalRent.dated (AdGlobal.Itp.dated (AdGlobal.VehicleOwnership.dated (AdGlobal.PensionSocial.dated AdGlobal.MF.dated))))) args
