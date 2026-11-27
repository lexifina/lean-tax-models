import PtGlobal.Model
import PtGlobal.CxxConcepts
import PtGlobal.Y2026.Model
import PtGlobal.CxeConcepts
import PtGlobal.HouseholdConcepts
import PtGlobal.MF
import PtGlobal.ThresholdAssessmentConcepts
import PtGlobal.IncomeCharacterConcepts
import PtGlobal.StampScope
import PtGlobal.VehicleDates
import PtGlobal.GroupStateBase
import PtGlobal.LossLimit
import PtGlobal.ProfessionalRevenue
-- statutory corrections (cover/MF): PtGlobal.MF.dated wraps PtGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (PtGlobal.HouseholdConcepts.dated (PtGlobal.CxxConcepts.wrap (PtGlobal.CxeConcepts.wrapD PtGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `ptglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PtGlobal.model args
/- CIRS art.28 requires prior-year facts; art.32 requires the accounting costs. -/
def businessRegimeCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (let ads := (TaxKernel.arrField g.household.raw "adults").toList
       let regular := ads.filter fun a => (g.year != 2025 && g.year != 2026) ||
         PtGlobal.ProfessionalRevenue.finalServiceBase a == 0
       (if regular.any (fun a => PtGlobal.HouseholdConcepts.num a "businessRevenue" > 0 &&
             !PtGlobal.HouseholdConcepts.has a "priorYearBusinessRevenue") then
         ["1100 incomplete: prior-year business revenue is missing; current revenue is a stated stand-in for regime continuity"] else []) ++
       (if regular.any (fun a => PtGlobal.HouseholdConcepts.num a "businessRevenue" > 0 &&
             !PtGlobal.HouseholdConcepts.ptSimpl a && !PtGlobal.HouseholdConcepts.has a "businessCosts") then
         ["1100 incomplete: organized-accounting business costs are missing; no business profit is computed"] else [])) }

def datedBusinessRegimeCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessRegimeCoverage d.base, years := d.years.map businessRegimeCoverage }

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (PtGlobal.LossLimit.dated (PtGlobal.GroupStateBase.dated (PtGlobal.VehicleDates.dated (PtGlobal.StampScope.dated (PtGlobal.IncomeCharacterConcepts.dated (PtGlobal.ThresholdAssessmentConcepts.dated (datedBusinessRegimeCoverage (PtGlobal.ProfessionalRevenue.dated (PtGlobal.CxxConcepts.wrap (PtGlobal.CxeConcepts.wrapD PtGlobal.MF.dated)))))))))) args
