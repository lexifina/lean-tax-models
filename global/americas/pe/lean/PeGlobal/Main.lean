import PeGlobal.SharedWiring
import PeGlobal.Model
import PeGlobal.CxxConcepts
import PeGlobal.Y2026.Model
import PeGlobal.CxeConcepts
import PeGlobal.HouseholdConcepts
import PeGlobal.Interest
import PeGlobal.Pension
import PeGlobal.EarnedIncome
import PeGlobal.RentalSource
import PeGlobal.AnnualVehicle
import PeGlobal.AggregateSecurities

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PeGlobal.model) args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain PeGlobal.Pension.legacyMain (PeGlobal.AnnualVehicle.dated (PeGlobal.AggregateSecurities.dated (PeGlobal.RentalSource.dated (PeGlobal.Consumption.datedScoped (PeGlobal.Pension.dated (PeGlobal.EarnedIncome.dated (PeGlobal.Interest.dated (PeGlobal.SharedWiring.dated (PeGlobal.CxxConcepts.wrap (PeGlobal.HouseholdConcepts.dated (PeGlobal.CxeConcepts.wrapD PeGlobal.dated))))))))))) args
