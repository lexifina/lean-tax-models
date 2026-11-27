import ToGlobal.Model
import ToGlobal.Y2026.Model
import ToGlobal.HouseholdConcepts
import ToGlobal.MF
import ToGlobal.IncomeClasses
import ToGlobal.TariffItems
import ToGlobal.RetirementAge
import ToGlobal.FinalWages
import ToGlobal.ServicePayments
import ToGlobal.OrdinaryInterest
import ToGlobal.RoadVehicles
import ToGlobal.ConsumptionCredits
-- statutory corrections (cover/MF6): ToGlobal.MF.dated wraps ToGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ToGlobal.model args
def main (args : List String) : IO UInt32 :=
  let model := ToGlobal.TariffItems.dated (ToGlobal.IncomeClasses.dated ToGlobal.MF.dated)
  let model := ToGlobal.FinalWages.dated (ToGlobal.RetirementAge.dated model)
  let model := ToGlobal.ServicePayments.dated model
  let model := ToGlobal.OrdinaryInterest.dated model
  let model := ToGlobal.RoadVehicles.dated model
  let model := ToGlobal.ConsumptionCredits.dated model
  TaxKernel.Global.datedMain legacyMain (ToGlobal.HouseholdConcepts.dated model) args
