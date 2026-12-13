import LiGlobal.Payroll
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LiGlobal.Pension
open TaxKernel TaxKernel.Global Lean

private def itemKey := "_liRoutedPensionItems"
private def source := "SteG Art. 12 Abs. 1 Bst. e, Art. 14 Abs. 2 Bst. e, Art. 15 Abs. 1 Bst. b und Abs. 2 Bst. k, Art. 16 Abs. 2 Bst. d, Art. 18-19"

private def route (model : GlobalModel) (entity : CanonGlobal) : HouseholdLine :=
  let household := model.route entity
  let items := (entity.incomes.zip (TaxKernel.K.«incomes».arr entity.raw).toList).filterMap fun (parsed, raw) =>
    if parsed.kind == .pension && raw.getObjValD TaxKernel.K.«amount».name != toJson (0 : Nat) then some raw else none
  if items.isEmpty && household.raw.getObjValD itemKey == .null then household else
    { household with raw := household.raw.setObjVal! itemKey (.arr items.toArray) }

private def international (raw : Json) : Bool :=
  ["foreign", "nonResident"].any (fun key => raw.getObjValD key != .null && raw.getObjValD key != .bool false) ||
    ["sourceCountry", "pensionSourceCountry"].any (fun key => raw.getObjValD key != .null && raw.getObjValD key != .str "LI")

private def receiptRp (raw : Json) (amount : Int) : Except String Int := do
  if international raw then throw "source, residence or treaty entitlement not established"
  let form := raw.getObjValD TaxKernel.K.«pensionPaymentForm».name
  if form != .null && form != .str "periodic" then throw "capital payments, rollover and annuity rights require separate facts"
  match TaxKernel.K.«pensionSource».str raw with
  | "liAhvPeriodic" | "liSurvivorPeriodic" | "liIvPeriodic" | "liAccidentDisabilityPeriodic" =>
    return amount * 100 * (BP - LiTax.pensionDeductionRate) / BP
  | "liOccupationalPeriodic" => return amount * 100
  | _ => throw "periodic LI social insurance, occupational, private, capital and foreign receipts are not interchangeable"

private def aggregateRp (adult : Adult) (raw : Json) : Except String Int := do
  let list := raw.getObjValD TaxKernel.K.«pensionBenefits».name
  if adult.pension == 0 && (list == .null || list == .arr #[]) && (raw.getObjValD TaxKernel.K.«pension».name == .null || raw.getObjValD TaxKernel.K.«pension».name == toJson (0 : Nat)) then return 0
  let some pension := (raw.getObjValD TaxKernel.K.«pension».name).getNat?.toOption | throw "nonnegative annual pension amount not established"
  if international raw then throw "source, residence or treaty entitlement not established"
  if raw.getObjValD TaxKernel.K.«pensionPaymentForm».name != .null && raw.getObjValD TaxKernel.K.«pensionPaymentForm».name != .str "periodic" then throw "capital payments and rollover require separate treatment"
  if list == .null || list == .arr #[] then return ← receiptRp raw pension
  if raw.getObjValD TaxKernel.K.«pensionSource».name != .null then throw "use either one benefit class or a reconciled allocation, not both"
  let some benefits := list.getArr?.toOption | throw "annual pension allocation is not a list"
  let mut total := 0
  let mut taxable := 0
  for benefit in benefits do
    let some amount := (benefit.getObjValD TaxKernel.K.«amount».name).getNat?.toOption | throw "benefit amount is not a nonnegative annual amount"
    total := total + amount
    if amount > 0 then taxable := taxable + (← receiptRp benefit amount)
  if total != pension then throw "benefit amounts do not reconcile to the adult's gross pension"
  return taxable

private def active (household : HouseholdLine) : Bool :=
  !(arrField household.raw itemKey).isEmpty || household.adults.zipIdx.any fun (adult, index) =>
    let raw := ((TaxKernel.K.«adults».arr household.raw)[index]?).getD .null
    adult.pension != 0 || (raw.getObjValD TaxKernel.K.«pension».name != .null && raw.getObjValD TaxKernel.K.«pension».name != toJson (0 : Nat)) ||
      (raw.getObjValD TaxKernel.K.«pensionBenefits».name != .null && raw.getObjValD TaxKernel.K.«pensionBenefits».name != .arr #[])

private def income (household : HouseholdLine) : Except String (List Int) := do
  if international household.raw || !["", "ordinary"].contains (TaxKernel.K.«municipalAssessment».str household.raw) then
    throw "ordinary resident assessment of domestic benefits not established"
  let mut incomes := #[]
  for (adult, index) in household.adults.zipIdx do
    let raw := ((TaxKernel.K.«adults».arr household.raw)[index]?).getD .null
    incomes := incomes.push (← aggregateRp adult raw)
  for item in arrField household.raw itemKey do
    let some amount := (item.getObjValD TaxKernel.K.«amount».name).getNat?.toOption | throw "additional pension amount not established"
    let some index := (match item.getObjVal? TaxKernel.K.«person».name with | .ok val => val.getNat?.toOption | .error _ => some 0) | throw "additional pension recipient not established"
    let some existing := incomes[index]? | throw "additional pension recipient outside the household"
    incomes := incomes.set! index (existing + (← receiptRp item amount))
  return incomes.toList

private def message (reason : String) := "Pension and dependent income taxes: " ++ reason ++ " (SteG Art. 12, 14-16)"

private def applyIncome (year : String) (household : HouseholdLine) (result : Json) : Json := Id.run do
  let detail := result.getObjValD TaxKernel.K.«detail».name
  if !active household || TaxKernel.K.«payrollUnpriced».bool detail then return result
  match income household with
  | .error reason =>
    let detail := ((detail.setObjVal! TaxKernel.K.«taxableIncome».name .null).setObjVal! TaxKernel.K.«pensionUnpriced».name (.bool true)).setObjVal! TaxKernel.K.«pensionSource».name (.str source)
    let changed := ((result.setObjVal! TaxKernel.K.«incomeTax».name .null).setObjVal! TaxKernel.K.«localIncomeTax».name .null).setObjVal! TaxKernel.K.«detail».name detail
    return changed.setObjVal! TaxKernel.K.«unsupported».name (.arr ((TaxKernel.K.«unsupported».arr result).push (.str (message reason))))
  | .ok pensions =>
    let earnings := (household.adults.zip pensions).zipIdx.map fun ((adult, pension), index) => Payroll.nonPensionRp year household adult index + pension
    let (base, state) := Payroll.assessment household earnings
    let localTax := divR .halfUp (divR .halfUp (state * LiTax.gemeindeZuschlagMin) BP) 100
    let detail := (((detail.setObjVal! TaxKernel.K.«taxableIncome».name (toJson base)).setObjVal! TaxKernel.K.«pensionStateRappen».name (toJson state)).setObjVal! TaxKernel.K.«pensionSource».name (.str source)).setObjVal! TaxKernel.K.«taxablePeriodicPensionRappen».name (toJson (sumInts pensions))
    return (((result.setObjVal! TaxKernel.K.«incomeTax».name (toJson (divR .halfUp state 100))).setObjVal! TaxKernel.K.«localIncomeTax».name (toJson localTax)).setObjVal! TaxKernel.K.«detail».name detail)

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    route := route model
    pit := fun args household => applyIncome (toString model.year) household (model.pit args household)
    pitCharges := fun result =>
      let detail := result.getObjValD TaxKernel.K.«detail».name
      (model.pitCharges result).filterMap fun item =>
        if !(item.isId legacyIncomeTaxId || item.isId legacyLocalIncomeTaxId) || TaxKernel.K.«pensionSource».str detail == "" then some item
        else if TaxKernel.K.«pensionUnpriced».bool detail then none
        else some { item with statute := item.statute ++ "; " ++ source }
    unsupported := fun args entity => model.unsupported args entity ++ (if entity.companyOnly then [] else
      let household := route model entity
      if !active household then [] else match income household with | .error reason => [message reason] | .ok _ => []) }

end LiGlobal.Pension
