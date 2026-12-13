import VuGlobal.Model
import VuGlobal.SupplyTaxConcepts
import VuGlobal.ConsumptionTaxConcepts
import VuGlobal.Y2026.Model
import VuGlobal.ExciseConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain VuGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (VuGlobal.ExciseConcepts.dated (VuGlobal.SupplyTaxConcepts.dated (VuGlobal.ConsumptionTaxConcepts.dated VuGlobal.Consumption.vat.threshold true VuGlobal.dated))) args
