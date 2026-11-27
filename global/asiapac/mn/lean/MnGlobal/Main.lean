import MnGlobal.Model
import MnGlobal.SupplyTaxConcepts
import MnGlobal.ConsumptionTaxConcepts
import MnGlobal.Y2026.Model
import MnGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MnGlobal.model args
def main (args : List String) : IO UInt32 :=
  -- VAT Law 2015 (lawId=11227) arts. 5.2 (50m compulsory threshold 2025-2026), 6.5 (voluntary registration from 20 % = 10m), 6.8 (continuing registration)
  TaxKernel.Global.datedMain legacyMain (MnGlobal.SupplyTaxConcepts.dated (MnGlobal.ConsumptionTaxConcepts.dated 49999999 true (MnGlobal.HouseholdConcepts.dated MnGlobal.dated))) args
