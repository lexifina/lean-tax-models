import ZaGlobal.Model
import ZaGlobal.DividendRecipients
import ZaGlobal.CxxConcepts
import ZaGlobal.Y2026.Model
import ZaGlobal.Periods
import ZaGlobal.Cover
import ZaGlobal.CxeConcepts
import ZaGlobal.HouseholdConcepts
import ZaGlobal.MF
import ZaGlobal.EmployeeSocial
import ZaGlobal.MunicipalProperty
-- statutory corrections (cover/MF): ZaGlobal.MF.dated wraps ZaGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (ZaGlobal.DividendRecipients.dated (ZaGlobal.HouseholdConcepts.dated (ZaGlobal.CxxConcepts.wrap (ZaGlobal.CxeConcepts.wrapD (ZaGlobal.EmployeeSocial.dated (ZaGlobal.MunicipalProperty.dated ZaGlobal.MF.dated))))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ZaGlobal.model args
-- optional statutory inputs: ZaGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.gainsMain legacyMain (ZaGlobal.DividendRecipients.dated (ZaGlobal.HouseholdConcepts.dated (ZaGlobal.CxxConcepts.wrap (ZaGlobal.CxeConcepts.wrapD (ZaGlobal.EmployeeSocial.dated (ZaGlobal.MunicipalProperty.dated ZaGlobal.MF.dated)))))) ZaGlobal.periods (ZaGlobal.MunicipalProperty.headingPeriods ZaGlobal.headings) ZaGlobal.gains args
