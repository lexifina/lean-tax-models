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

section L057D16
open TaxKernel TaxKernel.Global

-- provenance: property (L057 reviewer D16: on the base, 2026, MF and pre-VehicleFees models the typed family test selects exactly the families the former name test did (Vehicle25.family's name), and one occurs in each)
#guard let pre := NaGlobal.PropertyDuties.dated (NaGlobal.Vet.dated (NaGlobal.AssessedLoss.dated (NaGlobal.Msd.dated NaGlobal.MF.dated)))
  ([NaGlobal.model, NaGlobal.Y2026.model, NaGlobal.MF.dated.base] ++ NaGlobal.MF.dated.years ++ [pre.base] ++ pre.years).all fun m =>
    (m.families.all fun f => f.isFamily NaGlobal.Vehicle25.family == (f.name == NaGlobal.Vehicle25.family.name)) &&
    m.families.any (·.isFamily NaGlobal.Vehicle25.family)

end L057D16
