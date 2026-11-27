import RuGlobal.SocialIt
import RuGlobal.ShareAnnualLimit
import RuGlobal.RegistrationDuty
import RuGlobal.LossLimit
import RuGlobal.EntrepreneurFixed
import RuGlobal.CfcFixed
import RuGlobal.GiftProperty
import RuGlobal.CapitalPersons
import RuGlobal.VatSpecial
import RuGlobal.PropertyHolding
import RuGlobal.Npd
import RuGlobal.Injury
import RuGlobal.SocialReligious2026
import RuGlobal.TransportScope
import RuGlobal.MoscowPropertyRun
import RuGlobal.Model
import RuGlobal.CxxConcepts
import RuGlobal.Y2026.Model
import RuGlobal.CxeConcepts
import RuGlobal.HouseholdConcepts
import RuGlobal.MF
-- statutory corrections (cover/MF): RuGlobal.MF.dated wraps RuGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (RuGlobal.HouseholdConcepts.dated (RuGlobal.CxxConcepts.wrap (RuGlobal.CxeConcepts.wrapD RuGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `ruglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain RuGlobal.model args
def main (args : List String) : IO UInt32 :=
  RuGlobal.MoscowPropertyRun.main legacyMain (RuGlobal.SocialIt.dated (RuGlobal.RegistrationDuty.dated (RuGlobal.LossLimit.dated (RuGlobal.GiftProperty.dated (RuGlobal.VatSpecial.dated (RuGlobal.Npd.dated (RuGlobal.Injury.dated (RuGlobal.SocialReligious2026.dated (RuGlobal.TransportScope.dated (RuGlobal.HouseholdConcepts.dated (RuGlobal.CxxConcepts.wrap (RuGlobal.CxeConcepts.wrapD (RuGlobal.ShareAnnualLimit.dated (RuGlobal.PropertyHolding.dated (RuGlobal.CapitalPersons.dated (RuGlobal.CfcFixed.dated (RuGlobal.EntrepreneurFixed.dated RuGlobal.MF.dated))))))))))))))))) args
