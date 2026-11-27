import SbGlobal.Model
import SbGlobal.Y2026.Model
import SbGlobal.HouseholdConcepts
import SbGlobal.MF
import SbGlobal.AssetTreatmentConcepts
import SbGlobal.VehicleLicence
import SbGlobal.ResidentInterest
-- statutory corrections (cover/MF6): SbGlobal.MF.dated wraps SbGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SbGlobal.model args
def main (args : List String) : IO UInt32 :=
  let model := SbGlobal.AssetTreatmentConcepts.dated (SbGlobal.HouseholdConcepts.dated SbGlobal.MF.dated)
  let withScopeNotes := SbGlobal.Consumption.withScopeNotes ∘ SbGlobal.Property.withScopeNotes ∘
    SbGlobal.Corporate.withScopeNotes ∘ SbGlobal.ResidentInterest.withExemptInterest
  SbGlobal.VehicleLicence.datedScopedMain legacyMain
    { model with base := withScopeNotes model.base, years := model.years.map withScopeNotes }
    SbGlobal.Property.hasHoniaraParcels SbGlobal.Property.withHoniaraRates args
