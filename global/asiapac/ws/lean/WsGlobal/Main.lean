import WsGlobal.Model
import WsGlobal.SupplyTaxConcepts
import WsGlobal.ConsumptionTaxConcepts
import WsGlobal.Y2026.Model
import WsGlobal.HouseholdConcepts
import WsGlobal.MF
import WsGlobal.ExciseConcepts
-- statutory corrections (cover/MF6): WsGlobal.MF.dated wraps WsGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain WsGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (WsGlobal.ExciseConcepts.dated (WsGlobal.SupplyTaxConcepts.dated (WsGlobal.ConsumptionTaxConcepts.dated WsGlobal.Consumption.vat.threshold true (WsGlobal.HouseholdConcepts.dated WsGlobal.MF.dated)))) args
