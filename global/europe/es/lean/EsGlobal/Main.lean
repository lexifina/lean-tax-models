import EsGlobal.Model
import EsGlobal.HistoricalEmployer
import EsGlobal.CxxConcepts
import EsGlobal.Y2026.Model
import EsGlobal.HouseholdConcepts
import EsGlobal.CxeConcepts
import EsGlobal.MF
import EsGlobal.IncomeCharacterConcepts
import EsGlobal.AssetTreatmentConcepts
-- statutory corrections (cover/MF): EsGlobal.MF.dated wraps EsGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (EsGlobal.HouseholdConcepts.dated (EsGlobal.CxxConcepts.wrap (EsGlobal.CxeConcepts.wrapD EsGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `esglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain EsGlobal.model args
def main (args : List String) : IO UInt32 :=
  let model := EsGlobal.HistoricalEmployer.dated (EsGlobal.AssetTreatmentConcepts.dated (EsGlobal.IncomeCharacterConcepts.dated (EsGlobal.HouseholdConcepts.dated (EsGlobal.CxxConcepts.wrap (EsGlobal.CxeConcepts.wrapD EsGlobal.MF.dated)))))
  TaxKernel.Global.datedMain legacyMain (EsGlobal.Cover.datedArt93 model) args
