import PhGlobal.Model
import PhGlobal.Y2026.Model
import PhGlobal.Y2026.FourPs
import PhGlobal.CxeConcepts
import PhGlobal.MF
import PhGlobal.Residence
import PhGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): PhGlobal.MF.dated wraps PhGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (PhGlobal.HouseholdConcepts.dated (PhGlobal.CxeConcepts.wrapD PhGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PhGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => !(d.kind == .home || d.kind == .realEstate || d.kind == .land || d.kind == .listedShares || d.kind == .unlistedShares)) then
        ["1100 incomplete: household disposals outside listed/unlisted shares and real property require ordinary-income classification and section39 holding-period rules not computed by this model"]
       else []) ++
      (if (TaxKernel.arrField g.household.raw "adults").toList.any (fun a =>
          TaxKernel.intField a "employerHousingValue" > 0 || TaxKernel.intField a "companyCarListPrice" > 0) then
        ["1100 incomplete: ordinary employer fringe-benefit tax requires adult phEmployeeClass managerial or supervisory. No employer tax is computed for a missing class. Set phHousingForEmployer or phVehicleForEmployer for a benefit necessary to the business or for the employer's convenience or advantage. Section 25 special rates (phSection25FringeRate), other valuation categories, and any separate inclusion in employee compensation are not computed by these fringe-benefit rules."] else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

-- residence (G-gfr2c-PH, 2026-11-30): PhGlobal.Residence.dated wraps the concept layers (non-resident alien engaged in trade or business, NIRC s. 25 (A) (2))
-- 4Ps (fixq_gs136, 2026-12-04): PhGlobal.Y2026.FourPs.dated adds statutory RA 11310 conditional cash grants on the 2026 key only
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (PhGlobal.Y2026.FourPs.dated (PhGlobal.Residence.dated (datedBusinessDisposalCoverage (PhGlobal.HouseholdConcepts.dated (PhGlobal.CxeConcepts.wrapD PhGlobal.MF.dated))))) args
