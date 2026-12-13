import LrGlobal.Model
import LrGlobal.Y2026.Model
import LrGlobal.HouseholdConcepts
import LrGlobal.BeverageExcise
import LrGlobal.InvestmentGains
import LrGlobal.TobaccoExcise

namespace LrGlobal
open TaxKernel.Global

def withoutGstPurchaseCredit (model : GlobalModel) : GlobalModel :=
  { model with families := model.families.map fun family =>
      if family.isFamily vat then
        { family with run := fun args facts prior =>
            family.run args { facts with company := { facts.company with inputs := [] } } prior }
      else family }

def gstPurchaseCredits (model : DatedModel) : DatedModel :=
  { base := withoutGstPurchaseCredit model.base,
    years := model.years.map fun yearModel =>
      if (toString yearModel.year) == "2026" then withoutGstPurchaseCredit yearModel else yearModel }

def customsCoverage (model : DatedModel) : DatedModel :=
  { model with years := model.years.map fun yearModel =>
      if (toString yearModel.year) == "2026" then
        { yearModel with unsupported := fun args facts =>
            yearModel.unsupported args facts ++ tariff.unknown facts }
      else yearModel }

end LrGlobal

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LrGlobal.model args
def main (args : List String) : IO UInt32 :=
  let datedWithCoverage := LrGlobal.customsCoverage LrGlobal.dated
  TaxKernel.Global.datedMain legacyMain
    (LrGlobal.TobaccoExcise.dated (LrGlobal.BeverageExcise.dated
      (LrGlobal.HouseholdConcepts.dated (LrGlobal.InvestmentGains.dated (LrGlobal.gstPurchaseCredits datedWithCoverage))))) args
