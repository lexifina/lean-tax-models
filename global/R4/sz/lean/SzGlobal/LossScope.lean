import SzGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SzGlobal.LossScope
open TaxKernel TaxKernel.Global Lean

private def investmentTaxBase (household : HouseholdLine) : HouseholdLine :=
  if household.dividends + household.interest < 0 then
    let raw := match household.raw with
      | .obj _ => (household.raw.setObjVal! TaxKernel.K.«dividends».name (toJson (0 : Int))).setObjVal! TaxKernel.K.«interest».name (toJson (0 : Int))
      | _ => household.raw
    { household with dividends := 0, interest := 0, raw }
  else household

def currentTaxBase (household : HouseholdLine) : HouseholdLine :=
  let household := investmentTaxBase household
  if household.rentalIncome < 0 || household.adults.any (fun adult => adult.selfEmployment < 0) then
    let raw := match household.raw with
      | .obj _ =>
        let originalAdults := TaxKernel.K.«adults».arr household.raw
        let adjustedAdults := household.adults.zipIdx.foldl (fun rows (adult, index) =>
          if adult.selfEmployment < 0 && index < rows.size then
            rows.modify index (fun item => item.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (0 : Int)))
          else rows) originalAdults
        let raw := if adjustedAdults == originalAdults then household.raw
                   else household.raw.setObjVal! TaxKernel.K.«adults».name (.arr adjustedAdults)
        if household.rentalIncome < 0 then raw.setObjVal! TaxKernel.K.«rentalIncome».name (toJson (0 : Int)) else raw
      | _ => household.raw
    { household with
      adults := household.adults.map fun adult => { adult with selfEmployment := pos adult.selfEmployment }
      rentalIncome := pos household.rentalIncome
      raw }
  else household

def dated (model : DatedModel) : DatedModel :=
  let scope (year : GlobalModel) := { year with pit := fun args household => year.pit args (currentTaxBase household) }
  { model with base := scope model.base, years := model.years.map scope }

def legacy (args : List String) : IO UInt32 :=
  TaxKernel.worldMain { SzTax.country with
    compute := fun household => SzTax.country.compute (currentTaxBase household)
    computeWith := fun options household => SzTax.country.computeWith options (currentTaxBase household) } args

end SzGlobal.LossScope
