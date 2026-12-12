import CzGlobal.Model
import CzGlobal.CxxConcepts
import CzGlobal.Y2026.Model
import CzGlobal.CxeConcepts
import CzGlobal.HouseholdConcepts
import CzGlobal.MF
import CzGlobal.ThresholdAssessmentConcepts
import CzGlobal.AssetTreatmentConcepts
import CzGlobal.EmployerDuty
import TaxKernel.Keys
-- statutory corrections (cover/MF): CzGlobal.MF.dated wraps CzGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (CzGlobal.HouseholdConcepts.dated (CzGlobal.CxxConcepts.wrap (CzGlobal.CxeConcepts.wrapD CzGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

private def datedLegacyMain (args : List String) : IO UInt32 :=
  legacyMain args fun household =>
    -- ZDP §16(1)–(2): use the tax year's indexed bracket, including on household JSONL.
    if (household.getObjVal? TaxKernel.K.«year».name).toOption == some (Lean.toJson (2026 : Nat)) then
      some (CzGlobal.Y2026.pitLine26 args household)
    else none

/-- `czglobal`: household JSONL or, with `--global`, the kernel 2.0 model. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CzGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain datedLegacyMain (CzGlobal.EmployerDuty.dated (CzGlobal.EmployerMonthly.dated (CzGlobal.AssetTreatmentConcepts.dated (CzGlobal.ThresholdAssessmentConcepts.dated (CzGlobal.HouseholdConcepts.dated (CzGlobal.CxxConcepts.wrap (CzGlobal.CxeConcepts.wrapD CzGlobal.MF.dated))))))) args
