import LiGlobal.Payroll

namespace LiGlobal.Pension
open TaxKernel TaxKernel.Global Lean

private def itemKey := "_liRoutedPensionItems"
private def source := "SteG Art. 12 Abs. 1 Bst. e, Art. 14 Abs. 2 Bst. e, Art. 15 Abs. 1 Bst. b und Abs. 2 Bst. k, Art. 16 Abs. 2 Bst. d, Art. 18-19"

private def route (model : GlobalModel) (entity : CanonGlobal) : Canon :=
  let household := model.route entity
  let items := (entity.incomes.zip (arrField entity.raw "incomes").toList).filterMap fun (parsed, raw) =>
    if parsed.kind == .pension && raw.getObjValD "amount" != toJson (0 : Nat) then some raw else none
  if items.isEmpty && household.raw.getObjValD itemKey == .null then household else
    { household with raw := household.raw.setObjVal! itemKey (.arr items.toArray) }

private def international (raw : Json) : Bool :=
  ["foreign", "nonResident"].any (fun key => raw.getObjValD key != .null && raw.getObjValD key != .bool false) ||
    ["sourceCountry", "pensionSourceCountry"].any (fun key => raw.getObjValD key != .null && raw.getObjValD key != .str "LI")

private def receiptRp (raw : Json) (amount : Int) : Except String Int := do
  if international raw then throw "source, residence or treaty entitlement not established"
  let form := raw.getObjValD "pensionPaymentForm"
  if form != .null && form != .str "periodic" then throw "capital payments, rollover and annuity rights require separate facts"
  match strField raw "pensionSource" with
  | "liAhvPeriodic" | "liSurvivorPeriodic" | "liIvPeriodic" | "liAccidentDisabilityPeriodic" =>
    return amount * 100 * (BP - LiTax.pensionDeductionRate) / BP
  | "liOccupationalPeriodic" => return amount * 100
  | _ => throw "periodic LI social insurance, occupational, private, capital and foreign receipts are not interchangeable"

private def aggregateRp (adult : Adult) (raw : Json) : Except String Int := do
  let list := raw.getObjValD "pensionBenefits"
  if adult.pension == 0 && (list == .null || list == .arr #[]) && (raw.getObjValD "pension" == .null || raw.getObjValD "pension" == toJson (0 : Nat)) then return 0
  let some pension := (raw.getObjValD "pension").getNat?.toOption | throw "nonnegative annual pension amount not established"
  if international raw then throw "source, residence or treaty entitlement not established"
  if raw.getObjValD "pensionPaymentForm" != .null && raw.getObjValD "pensionPaymentForm" != .str "periodic" then throw "capital payments and rollover require separate treatment"
  if list == .null || list == .arr #[] then return ← receiptRp raw pension
  if raw.getObjValD "pensionSource" != .null then throw "use either one benefit class or a reconciled allocation, not both"
  let some benefits := list.getArr?.toOption | throw "annual pension allocation is not a list"
  let mut total := 0
  let mut taxable := 0
  for benefit in benefits do
    let some amount := (benefit.getObjValD "amount").getNat?.toOption | throw "benefit amount is not a nonnegative annual amount"
    total := total + amount
    if amount > 0 then taxable := taxable + (← receiptRp benefit amount)
  if total != pension then throw "benefit amounts do not reconcile to the adult's gross pension"
  return taxable

private def active (household : Canon) : Bool :=
  !(arrField household.raw itemKey).isEmpty || household.adults.zipIdx.any fun (adult, index) =>
    let raw := ((arrField household.raw "adults")[index]?).getD .null
    adult.pension != 0 || (raw.getObjValD "pension" != .null && raw.getObjValD "pension" != toJson (0 : Nat)) ||
      (raw.getObjValD "pensionBenefits" != .null && raw.getObjValD "pensionBenefits" != .arr #[])

private def income (household : Canon) : Except String (List Int) := do
  if international household.raw || !["", "ordinary"].contains (strField household.raw "municipalAssessment") then
    throw "ordinary resident assessment of domestic benefits not established"
  let mut incomes := #[]
  for (adult, index) in household.adults.zipIdx do
    let raw := ((arrField household.raw "adults")[index]?).getD .null
    incomes := incomes.push (← aggregateRp adult raw)
  for item in arrField household.raw itemKey do
    let some amount := (item.getObjValD "amount").getNat?.toOption | throw "additional pension amount not established"
    let some index := (match item.getObjVal? "person" with | .ok val => val.getNat?.toOption | .error _ => some 0) | throw "additional pension recipient not established"
    let some existing := incomes[index]? | throw "additional pension recipient outside the household"
    incomes := incomes.set! index (existing + (← receiptRp item amount))
  return incomes.toList

private def message (reason : String) := "Pension and dependent income taxes: " ++ reason ++ " (SteG Art. 12, 14-16)"

private def applyIncome (year : String) (household : Canon) (result : Json) : Json := Id.run do
  let detail := result.getObjValD "detail"
  if !active household || boolField detail "payrollUnpriced" then return result
  match income household with
  | .error reason =>
    let detail := ((detail.setObjVal! "taxableIncome" .null).setObjVal! "pensionUnpriced" (.bool true)).setObjVal! "pensionSource" (.str source)
    let changed := ((result.setObjVal! "incomeTax" .null).setObjVal! "localIncomeTax" .null).setObjVal! "detail" detail
    return changed.setObjVal! "unsupported" (.arr ((arrField result "unsupported").push (.str (message reason))))
  | .ok pensions =>
    let earnings := (household.adults.zip pensions).zipIdx.map fun ((adult, pension), index) => Payroll.nonPensionRp year household adult index + pension
    let (base, state) := Payroll.assessment household earnings
    let localTax := divR .halfUp (divR .halfUp (state * LiTax.gemeindeZuschlagMin) BP) 100
    let detail := (((detail.setObjVal! "taxableIncome" (toJson base)).setObjVal! "pensionStateRappen" (toJson state)).setObjVal! "pensionSource" (.str source)).setObjVal! "taxablePeriodicPensionRappen" (toJson (sumInts pensions))
    return (((result.setObjVal! "incomeTax" (toJson (divR .halfUp state 100))).setObjVal! "localIncomeTax" (toJson localTax)).setObjVal! "detail" detail)

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    route := route model
    pit := fun args household => applyIncome model.year household (model.pit args household)
    pitCharges := fun result =>
      let detail := result.getObjValD "detail"
      (model.pitCharges result).filterMap fun item =>
        if !["incomeTax", "localIncomeTax"].contains item.tax || strField detail "pensionSource" == "" then some item
        else if boolField detail "pensionUnpriced" then none
        else some { item with statute := item.statute ++ "; " ++ source }
    unsupported := fun args entity => model.unsupported args entity ++ (if entity.companyOnly then [] else
      let household := route model entity
      if !active household then [] else match income household with | .error reason => [message reason] | .ok _ => []) }

end LiGlobal.Pension
