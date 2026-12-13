import ToGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ToGlobal.IncomeClasses
open TaxKernel TaxKernel.Global Lean

def assess (pit : List String → HouseholdLine → Json) (args : List String) (household : HouseholdLine) : Json :=
  let businessLoss := household.adults.any (·.selfEmployment < 0)
  if !businessLoss && household.rentalIncome ≥ 0 then pit args household else
  let taxable := { household with
    rentalIncome := pos household.rentalIncome
    adults := household.adults.map fun adult => { adult with selfEmployment := pos adult.selfEmployment } }
  let notes := TaxKernel.K.«unsupported».arr (pit args household)
  let notes := if businessLoss then notes.push (.str "Income Tax Act s 37: business loss carried to subsequent fiscal years; balance not tracked") else notes
  let result := pit args taxable
  let detail := (result.getObjVal? TaxKernel.K.«detail».name).toOption.getD (Json.mkObj [])
  (result.setObjVal! TaxKernel.K.«detail».name (detail.setObjVal! TaxKernel.K.«incomeClasses».name (.str "Income Tax Act ss 37(1), 55(2)-(4): employment, net business and net property income"))).setObjVal! TaxKernel.K.«unsupported».name (.arr notes)

def pensionNotice : String :=
  "Income Tax Act ss 11, 13(1)(g), 14(b), 19: pension not priced; a pension amount alone does not establish a statutory exemption, fund approval or income class"

def pensionDetail (result : Json) (household : HouseholdLine) : Json :=
  if !household.adults.any (·.pension != 0) then result else
  let notes := (TaxKernel.K.«unsupported».arr result).filter fun note =>
    !((note.getStr?).toOption.getD "").startsWith "pensions from approved funds are exempt"
  result.setObjVal! TaxKernel.K.«unsupported».name (.arr (notes.push (.str pensionNotice)))

def applyClasses (model : GlobalModel) : GlobalModel :=
  { model with
    pit := fun args household => pensionDetail (assess model.pit args household) household
    unsupported := fun args input =>
      let notes := model.unsupported args input
      let received := input.household.adults.any (·.pension != 0) || input.incomes.any (fun payment => payment.kind == .pension && payment.amount != 0)
      if !input.companyOnly && received then notes ++ [pensionNotice] else notes }

def dated (model : DatedModel) : DatedModel :=
  { base := applyClasses model.base, years := model.years.map applyClasses }

end ToGlobal.IncomeClasses
