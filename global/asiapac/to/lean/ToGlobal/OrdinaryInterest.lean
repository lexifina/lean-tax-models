import ToGlobal.FinalWages
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ToGlobal.OrdinaryInterest
open TaxKernel TaxKernel.Global Lean

def field (raw : Json) (key : String) : Json := (raw.getObjVal? key).toOption.getD Json.null

def privatePayer (raw : Json) : Bool :=
  field raw TaxKernel.K.«payer».name == .str "individual" && field raw TaxKernel.K.«payerResident».name == .bool true

def inScope (input : CanonGlobal) : Bool :=
  let household := input.household
  input.entity == .household && (TaxKernel.K.«adults».arr household.raw).all (fun adult =>
    ((adult.getObjVal? TaxKernel.K.«resident».name).toOption.isNone || field adult TaxKernel.K.«resident».name == .bool true) &&
    FinalWages.onlyFacts adult ["age", "wages", "resident", "toNrbfNotifiedRetirementAge", "toNrbfAgeEligibleWages"]) &&
    FinalWages.onlyFacts household.raw ["year", "id", "adults", "children", "married", "interest", "rentalIncome", "toSector"] &&
    FinalWages.personalHomeScope input &&
    FinalWages.incomeLineFacts input ["year", "id", "date", "schema", "country", "entity", "household", "incomes", "incomePayers", "consumption", "purchases", "assets"]

private structure Allocation where
  shares : List Int
  outside : Nat := 0
  invalid : Nat := 0

private def allocation? (input : CanonGlobal) : Option Allocation := do
  let interest := input.household.interest
  let count := input.household.adults.length
  let records := input.incomes.zipIdx.filter fun (item, _) => item.amount != 0 || item.withheld != 0
  guard (inScope input && (count == 1 || count == 2))
  if interest != 0 then
    let payer := field (field input.raw TaxKernel.K.«incomePayers».name) TaxKernel.K.«interest».name
    guard (count == 1 && interest > 0 && records.isEmpty && privatePayer payer && FinalWages.onlyFacts payer ["payer", "payerResident"])
    return { shares := [interest] }
  guard (!records.isEmpty)
  if count == 2 then
    guard (input.household.rentalIncome == 0 && (TaxKernel.K.«children».arr input.household.raw).all (fun child => FinalWages.onlyFacts child ["age"]) &&
      FinalWages.neutral (field input.raw TaxKernel.K.«incomePayers».name))
  let rawItems := TaxKernel.K.«incomes».arr input.raw
  let wages := records.filter fun (item, _) => item.kind == .wages
  let records ← if wages.isEmpty then pure records else do
    let property := records.filter fun (item, _) => item.kind != .wages
    guard (count == 2 && !property.isEmpty && FinalWages.householdScope input && FinalWages.mixedRecordsOK input &&
      ["interest", "rentalIncome"].all (fun key => FinalWages.neutral (field input.household.raw key)))
    guard (wages.all fun (item, idx) =>
      let raw := rawItems[idx]?.getD .null
      let adult := (TaxKernel.K.«adults».arr input.household.raw)[item.person]?.getD .null
      item.person < count && item.amount > 0 && item.withheld >= 0 && item.withheld <= item.amount &&
        FinalWages.neutral (field adult TaxKernel.K.«wages».name) && !item.foreign &&
        ((raw.getObjVal? TaxKernel.K.«foreign».name).toOption.isNone || field raw TaxKernel.K.«foreign».name == .bool false) &&
        ((raw.getObjVal? TaxKernel.K.«payer».name).toOption.isNone || ["individual", "company"].contains (TaxKernel.K.«payer».str raw)) &&
        ((raw.getObjVal? TaxKernel.K.«payerResident».name).toOption.isNone || field raw TaxKernel.K.«payerResident».name == .bool true) &&
        FinalWages.onlyFacts raw ["kind", "amount", "person", "foreign", "withheld", "payer", "payerResident", "date"] &&
        property.all (fun (other, _) => other.person != item.person))
    pure property
  if records.any (fun (item, _) => item.kind == .rent) then
    let dated := records.any fun (_, idx) =>
      let date := FinalWages.receiptDate input (rawItems[idx]?.getD .null)
      date != .null && date != .str ""
    guard ((count == 2 || (input.household.rentalIncome == 0 && dated)) && records.all (fun (item, idx) =>
      FinalWages.wholeAmount (rawItems[idx]?.getD Json.null) "amount" item.amount))
  guard (records.all fun (item, idx) =>
    let raw := rawItems[idx]?.getD Json.null
    let ordinary := (item.kind == .interest && privatePayer raw) ||
      (item.kind == .rent && ["individual", "company"].contains (TaxKernel.K.«payer».str raw))
    ordinary && item.amount > 0 && item.person < count && !item.foreign && item.withheld == 0 &&
    ((count == 1 && (raw.getObjVal? TaxKernel.K.«person».name).toOption.isNone) || (field raw TaxKernel.K.«person».name).getNat?.toOption == some item.person) &&
    ((raw.getObjVal? TaxKernel.K.«foreign».name).toOption.isNone || field raw TaxKernel.K.«foreign».name == .bool false) &&
    ((raw.getObjVal? TaxKernel.K.«withheld».name).toOption.isNone || field raw TaxKernel.K.«withheld».name == toJson (0 : Int)) &&
    FinalWages.onlyFacts raw ["kind", "amount", "person", "foreign", "withheld", "payer", "payerResident", "date"])
  let timed := records.map fun (item, idx) => (item, FinalWages.receiptInYear? input (rawItems[idx]?.getD .null))
  let shares := (List.range count).map fun person => isum (timed.filterMap fun (item, period) =>
    if item.person == person && period == some true then some item.amount else none)
  let outside := (timed.filter (fun (_, period) => period == some false)).length
  let invalid := (timed.filter (fun (_, period) => period.isNone)).length
  return { shares, outside, invalid }

private def routedShares := "__toRoutedPropertyShares"

def routed (model : GlobalModel) (input : CanonGlobal) : HouseholdLine :=
  let household := model.route input
  match (allocation? input).map (·.shares) with
  | some [amount] =>
    { household with
      interest := 0
      rentalIncome := input.household.rentalIncome + amount
      raw := (household.raw.setObjVal! TaxKernel.K.«interest».name (toJson (0 : Int))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (input.household.rentalIncome + amount)) }
  | some [first, second] => { household with raw := household.raw.setObjVal! routedShares (toJson [first, second]) }
  | _ => if (household.raw.getObjVal? routedShares).isOk then { household with raw := household.raw.setObjVal! routedShares .null } else household

def assess (pit : List String → HouseholdLine → Json) (args : List String) (household : HouseholdLine) : Json := Id.run do
  let result := pit args household
  let shares := arrField household.raw routedShares
  if shares.size != 2 || household.adults.length != 2 then return result
  let adults := TaxKernel.K.«adults».arr household.raw
  let returns := household.adults.zipIdx.map fun (adult, idx) =>
    let share := (shares[idx]?.getD .null).getInt?.toOption.getD 0
    let facts := (household.raw.setObjVal! TaxKernel.K.«adults».name (.arr #[adults[idx]?.getD .null])).setObjVal! TaxKernel.K.«rentalIncome».name (toJson share)
    let facts := (facts.setObjVal! TaxKernel.K.«married».name (.bool false)).setObjVal! TaxKernel.K.«children».name (.arr #[])
    pit args { household with adults := [adult], rentalIncome := share, married := false, children := [], raw := facts }
  let taxable := isum (returns.map fun row => TaxKernel.K.«taxableIncome».int (field row TaxKernel.K.«detail».name))
  let detail := ((field result TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«taxableIncome».name (toJson taxable)).setObjVal! TaxKernel.K.«ordinaryPropertyByAdult».name (.arr shares)
  return (result.setObjVal! TaxKernel.K.«incomeTax».name (toJson (isum (returns.map fun row => TaxKernel.K.«incomeTax».int row)))).setObjVal! TaxKernel.K.«detail».name detail

def withInterest (model : GlobalModel) : GlobalModel :=
  { model with
    route := routed model
    pit := assess model.pit
    unsupported := fun args input => model.unsupported args input ++ (match allocation? input with
      | some allocation => (if allocation.outside > 0 then
          [s!"Income Tax Act ss 2, 11, 38-39: {allocation.outside} ordinary property receipt(s) outside the July–June fiscal year; gross and net resources still include all submitted receipts"] else []) ++
          (if allocation.invalid > 0 then [s!"Income Tax Act ss 2, 11, 38-39: {allocation.invalid} ordinary property receipt(s) with invalid dates not priced; ordinary assessment and net position are partial"] else [])
      | none => if input.entity == .household && !FinalWages.ordinaryWageInterest input && (input.household.interest != 0 || input.incomes.any (fun item => item.kind == .interest && (item.amount != 0 || item.withheld != 0))) then
          ["Income Tax Act ss 11, 14, 16(10), 55, 77, 89-90: interest not priced; owner allocation, ordinary or final treatment, exemption and any withholding credit must be established"] else []) }

def dated (model : DatedModel) : DatedModel :=
  { base := withInterest model.base, years := model.years.map withInterest }

end ToGlobal.OrdinaryInterest
