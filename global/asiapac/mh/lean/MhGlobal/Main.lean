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

section L057D16
open TaxKernel TaxKernel.Global

-- provenance: property (L057 reviewer D16: on the base, 2026 and pre-WageIncome models (the families WageIncome.wrap rewrites) the typed family test selects exactly the families the former name test did, and both families occur in each)
#guard let inner := MhGlobal.RoomTax.dated (MhGlobal.RetirementWages.dated (MhGlobal.Housing.dated (MhGlobal.WageStatus.dated (MhGlobal.ExciseConcepts.dated MhGlobal.dated))))
  ([MhGlobal.model, MhGlobal.Y2026.model, inner.base] ++ inner.years).all fun m =>
    (m.families.all fun f => (f.isFamily MhGlobal.Social.fam0 || f.isFamily MhGlobal.HealthFund.family25) ==
      [MhGlobal.Social.fam0.name, MhGlobal.HealthFund.name].contains f.name) &&
    m.families.any (·.isFamily MhGlobal.Social.fam0) && m.families.any (·.isFamily MhGlobal.HealthFund.family25)

end L057D16
