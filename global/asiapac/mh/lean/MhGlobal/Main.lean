import MhGlobal.Model
import MhGlobal.Y2026.Model
import MhGlobal.ExciseConcepts
import MhGlobal.WageStatus
import MhGlobal.Housing
import MhGlobal.RetirementWages
import MhGlobal.RoomTax
import MhGlobal.WageIncome

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MhGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MhGlobal.WageIncome.dated (MhGlobal.RoomTax.dated (MhGlobal.RetirementWages.dated (MhGlobal.Housing.dated (MhGlobal.WageStatus.dated (MhGlobal.ExciseConcepts.dated MhGlobal.dated)))))) args
