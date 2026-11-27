import NaGlobal.Model
import NaGlobal.VatRegistration
import NaGlobal.SupplyTaxConcepts
import NaGlobal.Y2026.Model
import NaGlobal.Periods
import NaGlobal.HouseholdConcepts
import NaGlobal.MF
import NaGlobal.CxeConcepts
import NaGlobal.Msd
import NaGlobal.AssessedLoss
import NaGlobal.Vet
import NaGlobal.PropertyDuties
import NaGlobal.VehicleFees
import NaGlobal.CompensationAssessment
import NaGlobal.WineDuty
-- statutory corrections (cover/MF6): NaGlobal.MF.dated wraps NaGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain NaGlobal.model args
def main (args : List String) : IO UInt32 :=
  let dated := NaGlobal.CompensationAssessment.dated (NaGlobal.VehicleFees.dated (NaGlobal.PropertyDuties.dated (NaGlobal.Vet.dated (NaGlobal.AssessedLoss.dated (NaGlobal.Msd.dated NaGlobal.MF.dated)))))
  TaxKernel.Global.headingMain (TaxKernel.worldMain NaGlobal.Msd.country25) (NaGlobal.SupplyTaxConcepts.dated (NaGlobal.VatRegistration.dated (NaGlobal.HouseholdConcepts.dated (NaGlobal.CxeConcepts.wrapD (NaGlobal.WineDuty.dated dated))))) NaGlobal.periods NaGlobal.headings args
