import SzGlobal.Model
import SzGlobal.Y2026.Model
import SzGlobal.HouseholdConcepts
import SzGlobal.MF
import SzGlobal.EnpfScope
import SzGlobal.LossScope
import SzGlobal.TrainingCoverage
import SzGlobal.FuelCoverage
import SzGlobal.MunicipalCoverage
import SzGlobal.ConveyanceCoverage
import SzGlobal.WageRecords
import SzGlobal.BusinessIncomeRecords
import SzGlobal.PensionRecords
import SzGlobal.ExciseClassScope
import SzGlobal.VatSalesTurnover
import SzGlobal.RentalSource
import SzGlobal.RoyaltyCoverage
-- statutory corrections (cover/MF6): SzGlobal.MF.dated wraps SzGlobal.dated; concept layers build on it (MF3 order)

private def withCustomsCoverage (model : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { model with years := model.years.map fun year =>
      if (toString year.year) != "2026" then year else
        { year with unsupported := fun args entity =>
            let existing := year.unsupported args entity
            existing ++ (SzGlobal.tariff.unknown entity).filter (fun note => !existing.contains note) } }

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SzGlobal.model args
def main (args : List String) : IO UInt32 :=
  let dated :=
    (SzGlobal.RentalSource.recipientDated (SzGlobal.VatSalesTurnover.dated (SzGlobal.ExciseClassScope.dated (SzGlobal.PensionRecords.dated
      (SzGlobal.BusinessIncomeRecords.dated (SzGlobal.WageRecords.dated (SzGlobal.ConveyanceCoverage.dated
        (SzGlobal.MunicipalCoverage.dated (SzGlobal.FuelCoverage.dated (SzGlobal.TrainingCoverage.dated
          (SzGlobal.HouseholdConcepts.dated (SzGlobal.EnpfScope.dated (SzGlobal.LossScope.dated
            (SzGlobal.RoyaltyCoverage.dated (SzGlobal.RentalSource.dated SzGlobal.MF.dated)))))))))))))))
  TaxKernel.Global.datedMain SzGlobal.LossScope.legacy (withCustomsCoverage dated) args
