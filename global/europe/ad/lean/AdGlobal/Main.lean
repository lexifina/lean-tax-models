import AdGlobal.Model
import AdGlobal.Y2026.Model
import AdGlobal.HouseholdConcepts
import AdGlobal.MF
import AdGlobal.PensionSocial
import AdGlobal.VehicleOwnership
import AdGlobal.Itp
import AdGlobal.CommunalRent
import AdGlobal.FamilyReceipts
import AdGlobal.SavingsRecords
import AdGlobal.PropertyGains
import AdGlobal.SecuritiesGains
import AdGlobal.InsuranceIncome
import AdGlobal.PollTax
-- statutory corrections (cover/MF6): AdGlobal.MF.dated wraps AdGlobal.dated; concept layers build on it (MF3 order)

/-- `adglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain AdGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (AdGlobal.PollTax.dated (AdGlobal.HouseholdConcepts.dated (AdGlobal.InsuranceIncome.dated (AdGlobal.SecuritiesGains.dated (AdGlobal.PropertyGains.dated (AdGlobal.SavingsRecords.dated (AdGlobal.FamilyReceipts.dated (AdGlobal.CommunalRent.dated (AdGlobal.Itp.dated (AdGlobal.VehicleOwnership.dated (AdGlobal.PensionSocial.dated AdGlobal.MF.dated))))))))))) args
