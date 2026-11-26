import LiGlobal.Municipal

namespace LiGlobal.Payroll
open TaxKernel TaxKernel.Global Lean

def employmentReason (adult : Adult) (raw : Json) : Option String := Id.run do
  if adult.wages > 0 then
    let kind := strField raw "liEmploymentInsuranceClass"
    if (kind != "" && kind != "ordinary") || (raw.getObjValD "liEmploymentInsuranceClass" != .null && (raw.getObjValD "liEmploymentInsuranceClass").getStr?.isOk == false) then
      return some "employment insurance class outside ordinary compulsory domestic employment (AHVG Art. 34-39; FZEG Art. 44-46)"
    if intField raw "foreignWorkdays" > 0 || intField raw "wagesForWorkAbroad" > 0 then
      return some "applicable insurance state for foreign work not established (AHVG Art. 34)"
    let assessed := intField raw "socialContributionAssessmentBase"
    if assessed > 0 && assessed != adult.wages then
      return some "one adjusted contribution base does not identify both AHV wages and the per-employment ALV base (AHVG Art. 38; ALVG Art. 4)"
    if adult.age == 65 then
      return some "pay through the end of the retirement month and the per-employment ALV ceiling are not established (AHVG Art. 36; ALVG Art. 3-4)"
    if !(arrField raw "employments").isEmpty || (intField raw "employmentDays" 360 < 360 && intField raw "employmentDays" > 0) then
      return some "per-employment pay and proportional ceiling required (ALVG Art. 4, 30)"
  return none

private def reason (household : Canon) : Option String :=
  household.adults.zipIdx.findSome? fun (adult, index) =>
    employmentReason adult (((arrField household.raw "adults")[index]?).getD .null)

private def changed (year : String) (household : Canon) : Bool :=
  household.adults.any fun adult => adult.wages > 0 && (year == "2026" || adult.age < 18 || adult.age > 64)

private def dueRp (year : String) (adult : Adult) : Int :=
  if adult.wages ≤ 0 || adult.age < 18 || adult.age > 65 then 0 else
    let base := adult.wages
    let common := LiTax.ahv + LiTax.iv + (if year == "2026" then 200 else 0)
    divR .halfUp ((base * common + min base LiTax.alvCeiling * LiTax.alv) * 100) LiTax.TBP

private def cite (year : String) : String :=
  "AHVG Art. 34, 36, 38; IVG Art. 27; ALVG Art. 3, 4, 30; " ++
    (if year == "2026" then "FZEG Art. 44, 46 Bst. c (0.2 %); " else "FZG Art. 44-46; ") ++ "SteG Art. 16 Abs. 3 Bst. c"

def nonPensionRp (year : String) (household : Canon) (adult : Adult) : Int :=
  if changed year household then
    pos ((adult.wages - LiTax.employmentExpenses) * 100 - dueRp year adult) + adult.selfEmployment * 100
  else LiTax.erwerbOf adult.wages adult.selfEmployment 0 * 100

def assessment (household : Canon) (earnings : List Int) : Int × Int :=
  let joint := household.married && household.adults.length == 2
  let children : Int := household.childrenUnder 18
  let tariff := if joint then LiTax.tariffC else if household.adults.length == 1 && children > 0 then LiTax.tariffB else LiTax.tariffA
  let units := if joint then [earnings] else earnings.map fun amount => [amount]
  let bases := units.zipIdx.map fun (unit, index) =>
    pos (sumInts unit - (if index == 0 then children * LiTax.childDeduction * 100 else 0)) / 1000 * 10
  (sumInts bases, sumInts (bases.map (LiTax.tariffRp tariff)))

private def rated (year : String) (household : Canon) (result : Json) : Json := Id.run do
  let earnings := household.adults.map fun adult => nonPensionRp year household adult + LiTax.erwerbOf 0 0 adult.pension * 100
  let (taxBase, state) := assessment household earnings
  let localAmount := divR .halfUp (divR .halfUp (state * LiTax.gemeindeZuschlagMin) BP) 100
  let social := divR .halfUp (sumInts (household.adults.map (dueRp year))) 100
  let detail := ((result.getObjValD "detail").setObjVal! "taxableIncome" (toJson taxBase)).setObjVal! "payrollStateRappen" (toJson state)
  let detail := (detail.setObjVal! "payrollSource" (.str (cite year))).setObjVal! "note" (.str ("SteG Art. 16, 18-19: annual own contributions deducted before the ten-franc income floor (" ++ year ++ "); Gemeindezuschlag: default municipality convention"))
  return (((result.setObjVal! "incomeTax" (toJson (divR .halfUp state 100))).setObjVal! "localIncomeTax" (toJson localAmount)).setObjVal! "employeeSocial" (toJson social)).setObjVal! "detail" detail

private def unpriced (result : Json) (why : String) : Json :=
  let detail := (((result.getObjValD "detail").setObjVal! "taxableIncome" .null).setObjVal! "payrollUnpriced" (toJson true)).setObjVal! "payrollSource" (.str why)
  let reasonText := "Employee contributions and dependent income taxes: " ++ why
  let result := result.setObjVal! "unsupported" (.arr ((arrField result "unsupported").push (.str reasonText)))
  (((result.setObjVal! "employeeSocial" .null).setObjVal! "incomeTax" .null).setObjVal! "localIncomeTax" .null).setObjVal! "detail" detail

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    pit := fun args household =>
      let result := model.pit args household
      match reason household with
      | some why => unpriced result why
      | none => if changed model.year household then rated model.year household result else result
    pitCharges := fun result =>
      let detail := result.getObjValD "detail"
      (model.pitCharges result).filterMap fun item =>
        if !["employeeSocial", "incomeTax", "localIncomeTax"].contains item.tax || strField detail "payrollSource" == "" then some item
        else if boolField detail "payrollUnpriced" then none
        else if item.tax == "localIncomeTax" then some item
        else some { item with statute := if item.tax == "employeeSocial" then strField detail "payrollSource" else "SteG Art. 16, 18-19; " ++ strField detail "payrollSource" }
    unsupported := fun args entity => model.unsupported args entity ++ (if entity.companyOnly then [] else
      match reason (model.route entity) with
      | some why => ["Employee contributions and dependent income taxes: " ++ why]
      | none => []) }

end LiGlobal.Payroll
