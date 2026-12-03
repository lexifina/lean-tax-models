import SeGlobal.FamilyPay
import SeGlobal.Model
import SeGlobal.CxxConcepts
import SeGlobal.Y2026.Model
import SeGlobal.CxeConcepts
import SeGlobal.ShareLoss
import SeGlobal.HouseholdConcepts
import SeGlobal.MF
import SeGlobal.HistoricalEmployer
import SeGlobal.OwnerLoans
-- statutory corrections (cover/MF): SeGlobal.MF.dated wraps SeGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (SeGlobal.HouseholdConcepts.dated (SeGlobal.CxxConcepts.wrap (SeGlobal.CxeConcepts.wrapD SeGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- Preserve the PIT's named-locality completeness at the global output level. -/
private def withLocalityNotes (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  let wrap (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
    { m with unsupported := fun a g => m.unsupported a g ++
        (if g.companyOnly then [] else if m.year == "2026" then SETax26.localityNotes g.household ++ SETax26.rentalNotes g.household ++ SETax26.selfEmploymentNotes g.household ++
          (if a.contains "--euromod" then SeGlobal.Y2026.euromod2026RateNotes g.household
           else if a.contains "--oecd" then [] else SETax26.stockholmBurialSourceNotes g.household)
         else SETax.localityNotes g.household ++ SETax.rentalNotes g.household ++ SETax.selfEmploymentNotes g.household) }
  { d with base := wrap d.base, years := d.years.map wrap }

/-- `seglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SeGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SeGlobal.FamilyPay.dated (SeGlobal.OwnerLoans.wrapDated SeGlobal.OwnerLoans.params SeGlobal.OwnerLoans.params26 (withLocalityNotes (SeGlobal.HistoricalEmployer.dated (SeGlobal.Y2026.Property.datedPropertyNotes (SeGlobal.Other.datedVehicleStatus (SeGlobal.HouseholdConcepts.dated (SeGlobal.CxxConcepts.wrap (SeGlobal.ShareLoss.dated (SeGlobal.CxeConcepts.wrapD SeGlobal.MF.dated)))))))))) args
