import SsGlobal.Model
import SsGlobal.Y2026.Model
import SsGlobal.Gaming
import SsGlobal.AirService
import SsGlobal.Insurance
import SsGlobal.CareGoods
import SsGlobal.TobaccoGoods
import SsGlobal.Beverages
import SsGlobal.VehicleExcise
import SsGlobal.GovernmentContract

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain
    (SsGlobal.GovernmentContract.dated (SsGlobal.VehicleExcise.dated (SsGlobal.Beverages.dated
      (SsGlobal.TobaccoGoods.dated (SsGlobal.CareGoods.dated (SsGlobal.Insurance.dated
        (SsGlobal.AirService.dated (SsGlobal.Gaming.dated SsGlobal.dated)))))))) args
