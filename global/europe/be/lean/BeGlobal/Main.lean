import BeGlobal.Model
import BeGlobal.Y2026.Model
import BeGlobal.Cover
import BeGlobal.CxeConcepts
import BeGlobal.ShareLoss
import BeGlobal.AcquisitionYearScope
import BeGlobal.HouseholdConcepts
import BeGlobal.MF
import BeGlobal.OtherTaxes2025Run
-- statutory corrections (cover/MF): BeGlobal.MF.dated wraps BeGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (BeGlobal.HouseholdConcepts.dated (BeGlobal.CxeConcepts.wrapD BeGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/- `beglobal`: household contract or, with `--global`, global contract. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BeGlobal.model args
/-- Country-local household entry: ordinary calls receive the art133 correction.
Income2026 uses the separate 2026 PIT module, including its read fiscal credit;
earlier years retain the existing household computation apart from art133.
Global calls continue through their existing dated models. -/
def householdCountry : TaxKernel.Country :=
  { BETax.country with
    computeWith := fun args c =>
      if c.year == 2026 then
        BeGlobal.Y2026.fixOrdinaryFinancialGain26 c
          (BeGlobal.Y2026.fixParentAdditional26 args c
            (BeGlobal.Y2026.fixFiscalWorkBonus26 args c (BETax26.country.computeWith args c)))
      else BeGlobal.fixParentAdditional25 args c (BETax.country.computeWith args c) }

def householdMain (args : List String) : IO UInt32 :=
  TaxKernel.countryMain householdCountry args

def main (args : List String) : IO UInt32 :=
  BeGlobal.OtherTaxes2025Run.main householdMain (BeGlobal.AcquisitionYearScope.dated (BeGlobal.ShareLoss.dated (BeGlobal.HouseholdConcepts.dated (BeGlobal.CxeConcepts.wrapD BeGlobal.MF.dated)))) args
