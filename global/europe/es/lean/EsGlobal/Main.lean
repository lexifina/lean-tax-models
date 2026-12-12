import EsGlobal.Model
import EsGlobal.HistoricalEmployer
import EsGlobal.CxxConcepts
import EsGlobal.Y2026.Model
import EsGlobal.HouseholdConcepts
import EsGlobal.CxeConcepts
import EsGlobal.MF
import EsGlobal.IncomeCharacterConcepts
import EsGlobal.AssetTreatmentConcepts
import EsGlobal.OwnerLoans
import TaxKernel.Keys
import TaxKernel.KeyRead
-- statutory corrections (cover/MF): EsGlobal.MF.dated wraps EsGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (EsGlobal.HouseholdConcepts.dated (EsGlobal.CxxConcepts.wrap (EsGlobal.CxeConcepts.wrapD EsGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

private def householdMain (args : List String) : IO UInt32 :=
  legacyMainWith (fun input =>
    if TaxKernel.K.«year».nat input == 2026 then some (EsGlobal.Y2026.copyLine args input)
    else none) args -- PJC/297/2026 arts. 2–4, 16, 33: an explicit 2026 household uses the dated assessment, including worker MEI.

/-- Plain household lines retain the 1.x contract; `--global` uses the dated global model. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain EsGlobal.model args
def main (args : List String) : IO UInt32 :=
  let model := EsGlobal.OwnerLoans.wrapDated EsGlobal.OwnerLoans.params EsGlobal.OwnerLoans.params26 (EsGlobal.HistoricalEmployer.dated (EsGlobal.AssetTreatmentConcepts.dated (EsGlobal.IncomeCharacterConcepts.dated (EsGlobal.HouseholdConcepts.dated (EsGlobal.CxxConcepts.wrap (EsGlobal.CxeConcepts.wrapD EsGlobal.MF.dated))))))
  TaxKernel.Global.datedMain householdMain (EsGlobal.Cover.datedArt93 model) args
