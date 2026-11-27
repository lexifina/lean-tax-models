import MkGlobal.Model
import MkGlobal.CxxConcepts
import MkGlobal.Y2026.Model
import MkGlobal.HouseholdConcepts
import MkGlobal.MF
import MkGlobal.Gambling
import MkGlobal.Securities
import MkGlobal.EmployerBenefits
import MkGlobal.Interest
import MkGlobal.Insurance
import MkGlobal.RightsIncome
import MkGlobal.FarmReceipts
import MkGlobal.RecoverableWaste
import MkGlobal.OccasionalServices
import MkGlobal.ForestReceipts
import MkGlobal.BoardFees
import MkGlobal.CourtFees
import MkGlobal.AthleteReceipts
import MkGlobal.PracticeReceipts
import MkGlobal.VolunteerReceipts
import MkGlobal.ScholarshipReceipts
import MkGlobal.StateAwards
import MkGlobal.MedicalAssistance
import MkGlobal.InternationalAwards
import MkGlobal.RentalReceipts
-- statutory corrections (cover/MF): MkGlobal.MF.dated wraps MkGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (MkGlobal.HouseholdConcepts.dated (MkGlobal.CxxConcepts.wrap MkGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `mkglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MkGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain
    (MkGlobal.Interest.dated
      (MkGlobal.EmployerBenefits.dated
        (MkGlobal.Gambling.dated
          (MkGlobal.Corporate.datedNotes
            (MkGlobal.Other.withVehicleNotes
              (MkGlobal.Consumption.withFuelVatNotes
                (MkGlobal.Property.dated (MkGlobal.HouseholdConcepts.dated
                  (MkGlobal.CxxConcepts.wrap (MkGlobal.Securities.dated
                    (MkGlobal.Residence.dated MkGlobal.MF.dated)))))))))) |>
      MkGlobal.Insurance.dated |> MkGlobal.RightsIncome.dated |> MkGlobal.FarmReceipts.dated |>
      MkGlobal.RecoverableWaste.dated |> MkGlobal.OccasionalServices.dated |> MkGlobal.ForestReceipts.dated |>
      MkGlobal.BoardFees.dated |> MkGlobal.CourtFees.dated |> MkGlobal.AthleteReceipts.dated |> MkGlobal.PracticeReceipts.dated |> MkGlobal.VolunteerReceipts.dated |> MkGlobal.ScholarshipReceipts.dated |> MkGlobal.StateAwards.dated |> MkGlobal.MedicalAssistance.dated |> MkGlobal.InternationalAwards.dated |> MkGlobal.RentalReceipts.dated) args
