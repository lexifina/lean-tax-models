import ToGlobal.Y2026.Model

namespace ToGlobal.IncomeClasses
open TaxKernel TaxKernel.Global Lean

def assess (pit : List String → Canon → Json) (args : List String) (household : Canon) : Json :=
  let businessLoss := household.adults.any (·.selfEmployment < 0)
  if !businessLoss && household.rentalIncome ≥ 0 then pit args household else
  let taxable := { household with
    rentalIncome := pos household.rentalIncome
    adults := household.adults.map fun adult => { adult with selfEmployment := pos adult.selfEmployment } }
  let notes := arrField (pit args household) "unsupported"
  let notes := if businessLoss then notes.push (.str "Income Tax Act s 37: business loss carried to subsequent fiscal years; balance not tracked") else notes
  let result := pit args taxable
  let detail := (result.getObjVal? "detail").toOption.getD (Json.mkObj [])
  (result.setObjVal! "detail" (detail.setObjVal! "incomeClasses" (.str "Income Tax Act ss 37(1), 55(2)-(4): employment, net business and net property income"))).setObjVal! "unsupported" (.arr notes)

def pensionNotice : String :=
  "Income Tax Act ss 11, 13(1)(g), 14(b), 19: pension not priced; a pension amount alone does not establish a statutory exemption, fund approval or income class"

def pensionDetail (result : Json) (household : Canon) : Json :=
  if !household.adults.any (·.pension != 0) then result else
  let notes := (arrField result "unsupported").filter fun note =>
    !((note.getStr?).toOption.getD "").startsWith "pensions from approved funds are exempt"
  result.setObjVal! "unsupported" (.arr (notes.push (.str pensionNotice)))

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
