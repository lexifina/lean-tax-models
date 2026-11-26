import LiGlobal.Pension

namespace LiGlobal.BusinessIncome
open TaxKernel TaxKernel.Global Lean

private def marker := "_liBusinessAssessment"
private def provision := "SteG Art. 14 Abs. 2 Bst. b-c, Art. 16 Abs. 1 Bst. b und Abs. 2 Bst. b, Art. 17-19"
private def social := "2300 Self-employed contributions: taxable business profit does not establish the AHVG Art. 42 assessment or contributions paid"

private def domestic (raw : Json) : Bool :=
  ["foreign", "nonResident", "foreignPermanentEstablishment"].all (fun key => raw.getObjValD key == .null || raw.getObjValD key == .bool false) &&
  ["sourceCountry", "residenceCountry"].all (fun key => raw.getObjValD key == .null || raw.getObjValD key == .str "LI")

private def limitedProvision := "SteG Art. 6 Abs. 1-2, 4-5, Art. 16, 23 Abs. 1-5, Art. 75-77"
private def limitedReason := "the aggregate does not establish the Liechtenstein permanent-establishment profit, simplified or ordinary assessment, deductions and worldwide rate basis"

private def soleLimitedTrade (entity : CanonGlobal) : Bool :=
  let household := entity.household
  match household.adults with
  | [adult] =>
    adult.selfEmployment > 0 && adult.wages == 0 && adult.pension == 0 &&
    [household.interest, household.dividends, household.rentalIncome, household.capitalGains].all (· == 0) &&
    entity.incomes.isEmpty && entity.assets.isEmpty && entity.disposals.isEmpty && entity.transfers.isEmpty &&
    entity.raw.getObjValD "netWealth" == .null && (Municipal.limitedResidence entity household ||
      [entity.raw, household.raw].any fun raw => strField raw "municipalAssessment" == "limited")
  | _ => false

private def allocate (entity : CanonGlobal) : Except String (List (Nat × Nat)) := do
  if entity.entity != .household then return []
  if soleLimitedTrade entity then throw limitedReason
  let mut allocations := []
  for (item, raw) in entity.incomes.zip (arrField entity.raw "incomes").toList do
    if item.kind != .selfEmployment || raw.getObjValD "amount" == toJson (0 : Nat) then continue
    if !domestic entity.raw || !domestic entity.household.raw || !domestic raw ||
        ![Json.null, .str "ordinary"].contains (entity.household.raw.getObjValD "municipalAssessment") then
      throw "ordinary domestic resident assessment not established"
    if ![Json.null, toJson (0 : Nat)].contains (raw.getObjValD "withheld") then throw "withholding or credit requires separate facts"
    let some amount := (raw.getObjValD "amount").getNat?.toOption | throw "positive net income not established; loss or invalid amount requires separate assessment"
    let some index := (match raw.getObjVal? "person" with | .ok value => value.getNat?.toOption | .error _ => some 0) | throw "recipient not established"
    let some adult := (arrField entity.household.raw "adults")[index]? | throw "recipient outside the household"
    if !domestic adult then throw "recipient's domestic assessment not established"
    if strField raw "businessIncomeBasis" != "liOrdinaryTaxableNet" ||
        ![Json.null, .str "trade", .str "profession", .str "industry", .str "commerce"].contains (raw.getObjValD "businessActivity") then
      throw "ordinary taxable net trade or professional profit after deductions required; receipts, farm yield and business losses are not interchangeable"
    allocations := (index, amount) :: allocations
  return allocations

private def route (model : GlobalModel) (entity : CanonGlobal) : Canon := Id.run do
  let household := model.route entity
  match allocate entity with
  | .error reason => return { household with raw := household.raw.setObjVal! marker (.str reason) }
  | .ok [] => return if household.raw.getObjValD marker == .null then household else { household with raw := household.raw.setObjVal! marker .null }
  | .ok additions =>
    let adults := household.adults.zipIdx.map fun (adult, index) =>
      let net := additions.foldl (fun total entry => if entry.1 == index then total + (entry.2 : Int) else total) (0 : Int)
      { adult with selfEmployment := adult.selfEmployment + net }
    return { household with adults := adults, raw := household.raw.setObjVal! marker (.bool true) }

private def diagnostic (reason : String) :=
  if reason == limitedReason then "1100 Nonresident business-income assessment: " ++ reason ++ " (" ++ limitedProvision ++ ")"
  else "Additional business income and dependent income taxes: " ++ reason ++ " (" ++ provision ++ ")"

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    route := route model
    pit := fun args household => Id.run do
      let result := model.pit args household
      let status := household.raw.getObjValD marker
      if status == .null then return result
      let source := if status == .str limitedReason then limitedProvision else provision
      let detail := (result.getObjValD "detail").setObjVal! "businessIncomeSource" (.str source)
      if status == .bool true then return result.setObjVal! "detail" detail
      let detail := (detail.setObjVal! "businessIncomeUnpriced" (.bool true)).setObjVal! "taxableIncome" .null
      let reason := diagnostic (status.getStr?.toOption.getD "income basis not established")
      let result := result.setObjVal! "unsupported" (.arr ((arrField result "unsupported").push (.str reason)))
      return (((result.setObjVal! "incomeTax" .null).setObjVal! "localIncomeTax" .null).setObjVal! "detail" detail)
    pitCharges := fun result =>
      let detail := result.getObjValD "detail"
      (model.pitCharges result).filterMap fun item =>
        if !["incomeTax", "localIncomeTax"].contains item.tax || detail.getObjValD "businessIncomeSource" == .null then some item
        else if boolField detail "businessIncomeUnpriced" then none
        else some { item with statute := item.statute ++ "; " ++ provision }
    unsupported := fun args entity => model.unsupported args entity ++ (match allocate entity with
      | .error reason => [diagnostic reason, social] | .ok [] => [] | .ok _ => [social]) }

end LiGlobal.BusinessIncome
