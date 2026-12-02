import LcGlobal.Model
import LcGlobal.Y2026.Model
import LcGlobal.HouseholdConcepts
import LcGlobal.CustomsLevy

private def plan2026 : TaxKernel.Global.YearPlan :=
  { LcGlobal.Y2026.plan with
    families := fun name =>
      if name == LcGlobal.RealProperty.name then .replace [LcGlobal.RealProperty.family]
      else LcGlobal.Y2026.plan.families name
    unsupported := fun args g => LcGlobal.Y2026.plan.unsupported args g ++ LcGlobal.Consumption.constructionNotes g
      ++ LcGlobal.Consumption.sanitaryGoodsNotes g
      ++ LcGlobal.Consumption.photovoltaicNotes g }

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LcGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain
    (LcGlobal.CustomsLevy.dated (LcGlobal.HouseholdConcepts.dated
      { LcGlobal.dated with years := [LcGlobal.Y2026.withHome (LcGlobal.model.forYear plan2026)] })) args
