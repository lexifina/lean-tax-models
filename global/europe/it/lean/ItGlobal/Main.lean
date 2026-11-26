import ItGlobal.Model
import ItGlobal.CxxConcepts
import ItGlobal.Y2026.Model
import ItGlobal.HouseholdConcepts
import ItGlobal.CxeConcepts
import ItGlobal.MF
import ItGlobal.EmployeeScheme
import ItGlobal.LocalScope
-- statutory corrections (cover/MF): ItGlobal.MF.dated wraps ItGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (ItGlobal.HouseholdConcepts.dated (ItGlobal.CxxConcepts.wrap (ItGlobal.CxeConcepts.wrapD ItGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `itglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ItGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ItGlobal.HouseholdConcepts.dated (ItGlobal.CxxConcepts.wrap (ItGlobal.CxeConcepts.wrapD (ItGlobal.EmployeeScheme.dated ItGlobal.LocalScope.withCorrections)))) args
