import MnGlobal.Model
import MnGlobal.SupplyTaxConcepts
import MnGlobal.ConsumptionTaxConcepts
import MnGlobal.Y2026.Model
import MnGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MnGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MnGlobal.SupplyTaxConcepts.dated (MnGlobal.ConsumptionTaxConcepts.dated 50000000 false (MnGlobal.HouseholdConcepts.dated MnGlobal.dated))) args
