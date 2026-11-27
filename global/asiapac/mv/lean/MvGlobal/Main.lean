import MvGlobal.Model
import MvGlobal.Y2026.Model
import MvGlobal.HouseholdConcepts
import MvGlobal.TobaccoCustoms
import MvGlobal.CapitalGains

private def datedWithBankScope : TaxKernel.Global.DatedModel :=
  let model := MvGlobal.HouseholdConcepts.dated (MvGlobal.CapitalGains.dated MvGlobal.dated)
  { model with
    base := MvGlobal.TobaccoCustoms.applyTo model.base,
    years := model.years.map fun yearly =>
      let bankScoped :=
        { yearly with
          unsupported := fun args facts =>
            yearly.unsupported args facts ++ MvGlobal.Corporate.bankScopeNotes facts }
      MvGlobal.TobaccoCustoms.applyTo bankScoped }

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MvGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain datedWithBankScope args
