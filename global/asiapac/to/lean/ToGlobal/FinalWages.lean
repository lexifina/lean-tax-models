import ToGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ToGlobal.FinalWages
open TaxKernel TaxKernel.Global Lean

def neutral : Json → Bool
  | .null => true
  | .bool value => !value
  | .num value => value.mantissa == 0
  | .str value => value.isEmpty
  | .arr values => values.isEmpty
  | .obj fields => fields.isEmpty

def onlyFacts (raw : Json) (known : List String) : Bool :=
  match raw.getObj? with
  | .ok fields => fields.toList.all fun (key, value) => known.contains key || neutral value
  | .error _ => false

private def actualAmount? (raw : Json) (key : String) : Option Rat := do
  let value ← ((raw.getObjVal? key).toOption.bind fun field => field.getNum?.toOption)
  return mkRat value.mantissa (10 ^ value.exponent)

private def zeroFields (raw : Json) (keys : List String) : Bool :=
  keys.all fun key => neutral ((raw.getObjVal? key).toOption.getD .null)

def receiptOK (payment : Income) (raw : Json) : Bool :=
  payment.kind == .wages && !payment.foreign && (match actualAmount? raw "amount", actualAmount? raw "withheld" with
    | some gross, some paid => paid > 0 && paid ≤ gross | _, _ => false) &&
    (match raw.getObjVal? TaxKernel.K.«person».name with | .ok value => value.getNat?.isOk | .error _ => true) &&
    (match raw.getObjVal? TaxKernel.K.«foreign».name with | .ok value => value == .bool false | .error _ => true) &&
    onlyFacts raw ["kind", "amount", "person", "foreign", "withheld", "date", "payer", "payerResident"]

def wholeAmount (raw : Json) (key : String) (amount : Int) : Bool :=
  ((raw.getObjVal? key).toOption.bind fun value => value.getInt?.toOption) == some amount

def companyInterest (payment : Income) (raw : Json) : Bool :=
  payment.kind == .interest && !payment.foreign && payment.withheld > 0 && 10 * payment.withheld == payment.amount &&
    (raw.getObjVal? TaxKernel.K.«payer».name).toOption == some (.str "company") &&
    (raw.getObjVal? TaxKernel.K.«payerResident».name).toOption == some (.bool true) &&
    (match raw.getObjVal? TaxKernel.K.«foreign».name with | .ok value => value == .bool false | .error _ => true) &&
    onlyFacts raw ["kind", "amount", "person", "foreign", "withheld", "date", "payer", "payerResident"]

def mixedRecordsOK (input : CanonGlobal) : Bool :=
  let records := TaxKernel.K.«incomes».arr input.raw
  input.incomes.zipIdx.all fun (payment, idx) =>
    let raw := records[idx]?.getD Json.null
    wholeAmount raw "amount" payment.amount &&
      ((raw.getObjVal? TaxKernel.K.«withheld».name).toOption.isNone || wholeAmount raw "withheld" payment.withheld) &&
      ((payment.amount == 0 && payment.withheld == 0) || input.household.adults.length == 1 ||
        ((raw.getObjVal? TaxKernel.K.«person».name).toOption.bind fun value => value.getNat?.toOption) == some payment.person)

def personalHomeScope (input : CanonGlobal) : Bool := Id.run do
  let assets := (input.raw.getObjVal? TaxKernel.K.«assets».name).toOption.getD .null
  if assets == .null then return input.assets.isEmpty
  let .ok entries := assets.getArr? | return false
  if entries.isEmpty then return true
  if entries.size != 1 then return false
  let home := entries[0]?.getD .null
  let get := fun key => (home.getObjVal? key).toOption.getD .null
  let knownAmount := fun key lower => get key == .null || (get key).getInt?.toOption.any (· ≥ lower)
  return TaxKernel.K.«kind».str home == "home" && (get "primaryResidence" == .null || get "primaryResidence" == .bool true) &&
    (get "person" == .null || (get "person").getNat?.toOption.any (· < input.household.adults.length)) &&
    knownAmount "value" 0 && knownAmount "debt" 0 && knownAmount "assessed" (-1) &&
    (get "rent" == .null || (get "rent").getInt?.toOption == some 0) &&
    (get "annualValue" == .null || [some (-1 : Int), some 0].contains (get "annualValue").getInt?.toOption) &&
    onlyFacts home ["kind", "value", "debt", "assessed", "primaryResidence", "person", "annualValue"]

def incomeLineFacts (input : CanonGlobal) (known : List String) : Bool :=
  let year := ((input.raw.getObjVal? TaxKernel.K.«year».name).toOption.bind fun value => value.getNat?.toOption).getD input.year
  let snapshot := Json.str s!"{year}-07-01"
  let keys := if (input.raw.getObjVal? TaxKernel.K.«lawAsOf».name).toOption == some snapshot then "lawAsOf" :: known else known
  onlyFacts input.raw keys

def householdScope (input : CanonGlobal) (allowRent : Bool := false) : Bool :=
  let household := input.household
  household.interest == 0 && household.dividends == 0 && (allowRent || household.rentalIncome == 0) && household.capitalGains == 0 &&
    personalHomeScope input && input.disposals.isEmpty && input.transfers.isEmpty &&
    onlyFacts household.raw ["id", "year", "married", "adults", "children", "interest", "dividends", "rentalIncome",
      "capitalGains", "charitable", "pensionContributions", "toSector"] &&
    incomeLineFacts input ["id", "schema", "country", "entity", "year", "date", "household", "incomes", "consumption",
      "assets", "purchases", "disposals", "transfers"]

private def ordinaryReceipts? (input : CanonGlobal) (owner : Nat) (requireMixed : Bool) : Option (Int × Option Int × Bool) := do
  let aggregate := input.household.rentalIncome > 0
  guard (input.entity == .household &&
    (!requireMixed || input.incomes.any (fun item => item.kind == .wages && item.amount > 0)) &&
    householdScope input aggregate)
  let household := input.household.raw
  if aggregate then
    guard (wholeAmount household "rentalIncome" input.household.rentalIncome &&
      !input.incomes.any (fun item => item.kind == .rent && (item.amount != 0 || item.withheld != 0)))
  else guard (neutral ((household.getObjVal? TaxKernel.K.«rentalIncome».name).toOption.getD .null) &&
    (!requireMixed || input.incomes.any (fun item => (item.kind == .rent || item.kind == .interest) && item.amount > 0)))
  let adult := (TaxKernel.K.«adults».arr household)[owner]?.getD .null
  guard (onlyFacts household ["id", "year", "adults", "married", "children", "rentalIncome"] && onlyFacts adult ["age", "resident"] &&
    ((adult.getObjVal? TaxKernel.K.«resident».name).toOption.isNone || (adult.getObjVal? TaxKernel.K.«resident».name).toOption == some (.bool true)) &&
    (TaxKernel.K.«children».arr household).all (fun child => onlyFacts child ["age"]))
  let rawItems := TaxKernel.K.«incomes».arr input.raw
  guard (input.incomes.zipIdx.all fun (item, idx) =>
    let raw := rawItems[idx]?.getD .null
    let exact := wholeAmount raw "amount" item.amount &&
      ((raw.getObjVal? TaxKernel.K.«withheld».name).toOption.isNone || wholeAmount raw "withheld" item.withheld)
    if item.amount == 0 && item.withheld == 0 then exact || onlyFacts raw ["kind", "person"]
    else exact && item.amount > 0 && item.person == owner && !item.foreign &&
      ((raw.getObjVal? TaxKernel.K.«person».name).toOption.isNone || wholeAmount raw "person" owner) &&
      ((raw.getObjVal? TaxKernel.K.«foreign».name).toOption.isNone || (raw.getObjVal? TaxKernel.K.«foreign».name).toOption == some (.bool false)) &&
      onlyFacts raw ["kind", "amount", "person", "payer", "payerResident", "foreign", "withheld", "date"] &&
      (if item.kind == .rent then item.withheld == 0 && ["individual", "company"].contains (TaxKernel.K.«payer».str raw)
       else if item.kind == .interest then !aggregate && item.withheld == 0 && TaxKernel.K.«payer».str raw == "individual" &&
         (raw.getObjVal? TaxKernel.K.«payerResident».name).toOption == some (.bool true)
       else item.kind == .wages && item.withheld ≥ 0 && item.withheld ≤ item.amount &&
         ((raw.getObjVal? TaxKernel.K.«payer».name).toOption.isNone || ["individual", "company"].contains (TaxKernel.K.«payer».str raw))))
  let wages := input.incomes.filter fun item => item.kind == .wages && item.amount > 0
  let paid := if wages.all (fun item => item.withheld > 0) then some (isum (wages.map (·.withheld))) else none
  return (isum (wages.map (·.amount)), paid, aggregate)

private def wageRentKey := "__toOrdinaryWageRent"

def receiptDate (input : CanonGlobal) (raw : Json) : Json :=
  match (raw.getObjVal? TaxKernel.K.«date».name).toOption with
  | none | some .null => (input.raw.getObjVal? TaxKernel.K.«date».name).toOption.getD .null
  | some date => date

def receiptInYear? (input : CanonGlobal) (raw : Json) : Option Bool :=
  match receiptDate input raw with
  | .null | .str "" => some true
  | .str date => do
    guard (validDate date)
    let key ← dateKey? date
    return input.year * 10000 + 701 ≤ key && key < (input.year + 1) * 10000 + 701
  | _ => none

private def wageRent? (input : CanonGlobal) (requireMixed : Bool := true) : Option (Int × Option Int × Bool × Option (Nat × Int)) := do
  if input.household.adults.length == 1 then
    let (wages, paid, aggregate) ← ordinaryReceipts? input 0 true
    return (wages, paid, aggregate, none)
  guard (input.household.adults.length == 2 && input.household.rentalIncome == 0 && mixedRecordsOK input)
  let adults := TaxKernel.K.«adults».arr input.household.raw
  guard (adults.size == 2 && adults.all (fun adult => onlyFacts adult ["age", "resident"] &&
    ((adult.getObjVal? TaxKernel.K.«resident».name).toOption.isNone || (adult.getObjVal? TaxKernel.K.«resident».name).toOption == some (.bool true))))
  let payment ← input.incomes.find? fun item => item.amount > 0
  guard (payment.person < 2)
  let rawItems := TaxKernel.K.«incomes».arr input.raw
  let active := input.incomes.zipIdx.filter fun (item, _) => item.amount != 0 || item.withheld != 0
  guard (active.all fun (_, idx) =>
    let raw := rawItems[idx]?.getD .null
    (raw.getObjVal? TaxKernel.K.«payerResident».name).toOption.isNone || (raw.getObjVal? TaxKernel.K.«payerResident».name).toOption == some (.bool true))
  let periods := active.map fun (_, idx) => receiptInYear? input (rawItems[idx]?.getD .null)
  guard (periods.all Option.isSome)
  let (wages, paid, aggregate) ← ordinaryReceipts? input payment.person requireMixed
  let property := isum ((input.incomes.filter (fun item => item.kind == .rent || item.kind == .interest)).map (·.amount))
  return (wages, paid, aggregate, some (payment.person, property))

private def separateReturns? (input : CanonGlobal) : Option (List CanonGlobal) := do
  guard (input.household.adults.length == 2 && input.incomes.length ≥ 3)
  let entries := TaxKernel.K.«incomes».arr input.raw
  guard (entries.size == input.incomes.length && input.incomes.all (fun item => item.person < 2))
  let rows := input.incomes.zip entries.toList
  let parts := [0, 1].map fun owner =>
    let own := rows.filter fun (item, _) => item.person == owner
    { input with incomes := own.map Prod.fst, raw := input.raw.setObjVal! TaxKernel.K.«incomes».name (.arr (own.map Prod.snd).toArray) }
  guard (parts.all (fun part => (wageRent? part false).isSome) && parts.any (fun part => (wageRent? part).isSome))
  return parts

def ordinaryWageInterest (input : CanonGlobal) : Bool :=
  input.incomes.any (fun item => item.kind == .interest && item.amount > 0) && ((wageRent? input).isSome || (separateReturns? input).isSome)

private structure ReceiptPeriod where
  input : CanonGlobal
  outside : Nat := 0
  invalid : Nat := 0

private def wageRentPeriod (input : CanonGlobal) (requireMixed : Bool := true) : ReceiptPeriod := Id.run do
  if input.incomes.isEmpty || (wageRent? input requireMixed).isNone then return { input }
  let rawItems := TaxKernel.K.«incomes».arr input.raw
  let rows := input.incomes.zip rawItems.toList
  let status := fun (row : Income × Json) =>
    if row.1.amount == 0 && row.1.withheld == 0 then some true else receiptInYear? input row.2
  let outside := (rows.filter fun row => status row == some false).length
  let invalid := (rows.filter fun row => (status row).isNone).length
  if outside == 0 && invalid == 0 then return { input }
  let current := rows.filter fun row => status row == some true
  let ordinary := input.household.rentalIncome > 0 || current.any (fun (item, _) =>
    (item.kind == .rent || item.kind == .interest) && item.amount > 0)
  let selected := if invalid > 0 && !ordinary then current.filter (fun (item, _) => item.kind != .wages) else current
  let raw := input.raw.setObjVal! TaxKernel.K.«incomes».name (.arr (selected.map Prod.snd).toArray)
  return { input := { input with incomes := selected.map Prod.fst, raw }, outside, invalid }

private def routed (model : GlobalModel) (input : CanonGlobal) (separate : Bool := false) : HouseholdLine :=
  let mixed := wageRent? input (!separate)
  let mixedInterest := mixed.isSome && input.incomes.any (fun item => item.kind == .interest && item.amount > 0)
  let period := wageRentPeriod input (!separate)
  let input := period.input
  let household := model.route input
  let interest := if mixedInterest && input.household.adults.length == 1 then isum ((input.incomes.filter (·.kind == .interest)).map (·.amount)) else 0
  let household := if interest == 0 then household else
    let property := household.rentalIncome + interest
    { household with rentalIncome := property, raw := household.raw.setObjVal! TaxKernel.K.«rentalIncome».name (toJson property) }
  let propertyOnly := do
    let (_, _, _, some (owner, _)) ← mixed | none
    guard ((separate || period.outside > 0) && !input.incomes.any (fun item => item.kind == .wages && item.amount > 0))
    let amount := isum ((input.incomes.filter (fun item => item.kind == .rent || item.kind == .interest)).map (·.amount))
    guard (amount > 0)
    return (0, none, false, some (owner, amount))
  match wageRent? input <|> propertyOnly with
  | some (wages, paid, aggregate, recipient) =>
    let paid := if period.invalid == 0 then paid else none
    { household with raw := household.raw.setObjVal! wageRentKey (toJson (wages, paid, aggregate, recipient)) }
  | none => if (household.raw.getObjVal? wageRentKey).isOk then
      { household with raw := household.raw.setObjVal! wageRentKey .null } else household

private def withWageRent (pit : List String → HouseholdLine → Json) (args : List String) (household : HouseholdLine) : Json := Id.run do
  let result := pit args household
  let some receipt := (household.raw.getObjVal? wageRentKey).toOption | return result
  let .ok (wages, paid, aggregate, recipient) := fromJson? (α := Int × Option Int × Bool × Option (Nat × Int)) receipt | return result
  let view : Option HouseholdLine := match recipient with
    | none => some household
    | some (owner, property) => do
      let adult ← household.adults[owner]?
      let facts ← (TaxKernel.K.«adults».arr household.raw)[owner]?
      let raw := (household.raw.setObjVal! TaxKernel.K.«adults».name (.arr #[facts])).setObjVal! TaxKernel.K.«rentalIncome».name (toJson property)
      let raw := (raw.setObjVal! TaxKernel.K.«married».name (.bool false)).setObjVal! TaxKernel.K.«children».name (.arr #[])
      pure { household with adults := [adult], married := false, children := [], rentalIncome := property, raw }
  let some household := view | return result
  let adults := TaxKernel.K.«adults».arr household.raw
  let raw := household.raw.setObjVal! TaxKernel.K.«adults».name (.arr (adults.map fun adult => adult.setObjVal! TaxKernel.K.«wages».name (toJson wages)))
  let rated := pit args { household with adults := household.adults.map (fun adult => { adult with wages }), raw }
  let tax := TaxKernel.K.«incomeTax».int rated
  let detail := (result.getObjVal? TaxKernel.K.«detail».name).toOption.getD (.mkObj [])
  let ratedDetail := (rated.getObjVal? TaxKernel.K.«detail».name).toOption.getD (.mkObj [])
  let detail := detail.setObjVal! TaxKernel.K.«taxableIncome».name (toJson (TaxKernel.K.«taxableIncome».int ratedDetail))
  let detail := match recipient with | some (owner, _) => detail.setObjVal! TaxKernel.K.«ordinaryReceiptAdult».name (toJson owner) | none => detail
  let detail := match paid with
    | none => detail
    | some actual => if aggregate then detail.setObjVal! TaxKernel.K.«reportedEmploymentWithholding».name (toJson actual) else
      detail.setObjVal! TaxKernel.K.«employmentWithholdingSettlement».name (.mkObj [
      ("paid", toJson actual), ("applied", toJson (min tax actual)), ("balancePayable", toJson (pos (tax - actual))),
      ("overpaid", toJson (pos (actual - tax)))])
  return (result.setObjVal! TaxKernel.K.«incomeTax».name (toJson tax)).setObjVal! TaxKernel.K.«detail».name detail

private def returnsKey := "__toIndividualReceiptReturns"

private def routeReturns (model : GlobalModel) (input : CanonGlobal) : HouseholdLine :=
  let household := routed model input
  match separateReturns? input with
  | none => if (household.raw.getObjVal? returnsKey).isOk then { household with raw := household.raw.setObjVal! returnsKey .null } else household
  | some parts =>
    let markers := parts.map fun part => ((routed model part true).raw.getObjVal? wageRentKey).toOption.getD .null
    { household with raw := household.raw.setObjVal! returnsKey (.arr markers.toArray) }

private def assessReturns (pit : List String → HouseholdLine → Json) (args : List String) (household : HouseholdLine) : Json := Id.run do
  let markers := arrField household.raw returnsKey
  if markers.size != 2 then return withWageRent pit args household
  let result := pit args household
  let returns := markers.map fun marker => Id.run do
    if marker == .null then return Json.mkObj [("taxableIncome", toJson (0 : Int)), ("incomeTax", toJson (0 : Int))]
    let rated := withWageRent pit args { household with raw := household.raw.setObjVal! wageRentKey marker }
    let detail := (rated.getObjVal? TaxKernel.K.«detail».name).toOption.getD .null
    let row := Json.mkObj [("taxableIncome", toJson (TaxKernel.K.«taxableIncome».int detail)), ("incomeTax", toJson (TaxKernel.K.«incomeTax».int rated))]
    return match detail.getObjVal? TaxKernel.K.«employmentWithholdingSettlement».name with
      | .ok credit => row.setObjVal! TaxKernel.K.«employmentWithholdingSettlement».name credit
      | .error _ => row
  let total := fun key => isum (returns.toList.map fun row => intField row key)
  let detail := (result.getObjVal? TaxKernel.K.«detail».name).toOption.getD (.mkObj [])
  let detail := (detail.setObjVal! TaxKernel.K.«taxableIncome».name (toJson (total "taxableIncome"))).setObjVal! TaxKernel.K.«ordinaryReceiptsByAdult».name (.arr returns)
  return (result.setObjVal! TaxKernel.K.«incomeTax».name (toJson (total "incomeTax"))).setObjVal! TaxKernel.K.«detail».name detail

private def assessPeriod (input : CanonGlobal) : List Charge × List String := Id.run do
  if input.entity != .household then return ([], [])
  let rawItems := TaxKernel.K.«incomes».arr input.raw
  let receipts := input.incomes.zipIdx.filter fun (_, idx) => !zeroFields (rawItems[idx]?.getD .null) ["amount", "withheld"]
  if !receipts.any (fun (item, _) => item.kind == .wages) then
    return ([], [])
  if let some (_, paid, aggregate, _) := wageRent? input then
    return ([], ["NRBF: employee contribution on separate wage records is not computed"] ++ (if aggregate then
      ["Income Tax Act ss 55, 78, 89-90: reported rent and wages assessed; rental withholding and other credits not established from aggregate rent, balance payable not computed"] else if paid.isNone then
      [if ordinaryWageInterest input then "Income Tax Act ss 5, 76, 89: ordinary wages and property income assessed; complete employment withholding not established, balance payable not computed"
       else "Income Tax Act ss 5, 76, 89: ordinary wage and rent assessed; complete employment withholding not established, balance payable not computed"] else []))
  let adults := TaxKernel.K.«adults».arr input.household.raw
  let unknownOwner := receipts.any fun (item, idx) => item.person ≥ adults.size ||
    (match (rawItems[idx]?.getD Json.null).getObjVal? TaxKernel.K.«person».name with | .ok value => !value.getNat?.isOk | .error _ => false)
  let mut charges := []
  let mut notes := []
  for (adult, person) in input.household.adults.zipIdx do
    let own := receipts.filter (fun (item, _) => item.person == person)
    if own.any (fun (item, _) => item.kind == .wages) then
      let facts := adults[person]?.getD Json.null
      let mixed := own.any (fun (item, _) => item.kind == .interest)
      let eligible := !unknownOwner && householdScope input && adult.wages == 0 && adult.selfEmployment == 0 && adult.pension == 0 &&
        zeroFields input.household.raw ["interest", "dividends", "rentalIncome", "capitalGains"] &&
        zeroFields facts ["wages", "selfEmployment", "pension"] &&
        (match facts.getObjVal? TaxKernel.K.«resident».name with | .ok value => value == .bool true | .error _ => true) &&
        onlyFacts facts ["age", "wages", "selfEmployment", "pension", "resident", "toNrbfNotifiedRetirementAge", "toNrbfAgeEligibleWages"] &&
        (!mixed || mixedRecordsOK input) && own.all (fun (item, idx) =>
          let raw := rawItems[idx]?.getD Json.null
          receiptOK item raw || companyInterest item raw)
      if eligible then
        let records := own.filter (fun (item, _) => item.kind == .wages)
        let period := fun idx => receiptInYear? input (rawItems[idx]?.getD .null)
        if records.any (fun (_, idx) => (period idx).isNone) then
          notes := s!"Income Tax Act ss 2, 38–39, 69, 76, 90, adult {person + 1}: invalid wage receipt date; final withholding not determined for the fiscal year" :: notes
          continue
        let wages := records.filter (fun (_, idx) => period idx == some true)
        if wages.length != records.length then
          notes := s!"Income Tax Act ss 2, 38–39, 69, 76, 90, adult {person + 1}: wages received outside the July–June fiscal year excluded from final withholding; gross and net resources still include all submitted receipts" :: notes
        if wages.isEmpty then continue
        let total := fun key => wages.foldlM (m := Option) (fun (acc : Rat) (_, idx) => do
          return acc + (← actualAmount? (rawItems[idx]?.getD .null) key)) 0
        let some gross := total "amount" | continue
        let some paid := total "withheld" | continue
        if !gross.isInt || !paid.isInt then
          notes := s!"Income Tax Act ss 76, 90, adult {person + 1}: fiscal-year employment receipts or tax actually withheld include a fractional total; final charge cannot be represented in whole pa'anga" :: notes
          continue
        if gross.num != isum (wages.map (fun (item, _) => item.amount)) then
          notes := s!"Income Tax Act ss 76, 90, adult {person + 1}: final charge uses actual employment receipts; gross and net resources use separately rounded receipts" :: notes
        charges := charge .pit "Final tax withheld on employment income" gross.num id (fun _ => paid.num)
          (event := s!"employment withholding, adult {person + 1}")
          (statute := if mixed then "Income Tax Act ss 69(c), 76-77 and 90(1)(a), (2): actual employment withholding only; interest assessed separately"
            else "Income Tax Act ss 69(a), 76 and 90(1)(a), (2): actual tax withheld on domestic employment income; not ordinary chargeable income") :: charges
      else
        notes := s!"Income Tax Act ss 69, 76, 89-90, adult {person + 1}: wage record not priced; final withholding not established, ordinary assessment and credit on this record not computed" :: notes
  if unknownOwner then notes := "Income Tax Act s 69: income record has no identified adult; final wage withholding not determined" :: notes
  notes := "NRBF: employee contribution on separate wage records is not computed" :: notes
  return (charges.reverse, notes.reverse)

private def assessOne (input : CanonGlobal) (separate : Bool := false) : List Charge × List String :=
  let period := wageRentPeriod input (!separate)
  let (charges, notes) := assessPeriod period.input
  let kinds := if (separate && input.incomes.any (·.kind == .interest)) || ordinaryWageInterest input then TaxKernel.K.«employment or property».name else "wage or rent"
  let outside := if period.outside == 0 then [] else
    let year := if input.household.adults.length == 2 then s!" {input.year}/{input.year + 1}" else ""
    [s!"Income Tax Act ss 2, 11, 39, 69: {period.outside} {kinds} receipt(s) outside the fiscal year{year}; reported gross and net resources still include all submitted receipts"]
  let invalid := if period.invalid == 0 then [] else
    [s!"Income Tax Act ss 2, 39, 69, 89-90: {period.invalid} {kinds} receipt(s) with invalid dates; assessment partial, final withholding and settlement not determined"]
  (charges, notes ++ outside ++ invalid)

def assess (input : CanonGlobal) : List Charge × List String :=
  match separateReturns? input with
  | none => assessOne input
  | some parts =>
    let rows := parts.zipIdx.map fun (part, owner) =>
      let (charges, notes) := assessOne part true
      (charges, notes.map (fun note => if note.startsWith "NRBF:" then note else s!"Recipient {owner + 1}: {note}"))
    (rows.flatMap Prod.fst, (rows.flatMap Prod.snd).eraseDups)

def withReceipts (model : GlobalModel) : GlobalModel :=
  { model with
    route := routeReturns model
    pit := assessReturns model.pit
    families := model.families ++ [{ name := "Employment withholding", covers := [], run := fun _ input _ => (assess input).1 }]
    unsupported := fun args input => model.unsupported args input ++ (assess input).2 }

def dated (model : DatedModel) : DatedModel :=
  { base := withReceipts model.base, years := model.years.map withReceipts }

-- provenance: property (a decimal JSON amount is read exactly: 1234.5 = 12345 / 10; withheld 1200 <= 1234.5 is a valid receipt, 1235 > 1234.5 is not)
#guard receiptOK { kind := .wages, amount := 1234 } (Json.mkObj [("kind", Json.str "wages"), ("amount", Json.num ⟨12345, 1⟩), ("withheld", Lean.toJson (1200 : Nat))]) == true
#guard receiptOK { kind := .wages, amount := 1234 } (Json.mkObj [("kind", Json.str "wages"), ("amount", Json.num ⟨12345, 1⟩), ("withheld", Lean.toJson (1235 : Nat))]) == false
-- provenance: independent (model scope rule: resident-company interest whose withholding is exactly one tenth; 12 340 x 10 % = 1 234, 1 235 is not one tenth)
#guard companyInterest { kind := .interest, amount := 12340, withheld := 1234 } (Json.mkObj [("payer", Json.str "company"), ("payerResident", Json.bool true)]) == true
#guard companyInterest { kind := .interest, amount := 12340, withheld := 1235 } (Json.mkObj [("payer", Json.str "company"), ("payerResident", Json.bool true)]) == false
-- provenance: statute (Income Tax Act Cap. 11.05 s. 2 "(b) in any other case, the period of 12 months ending on 30 June;"; model key year Y = 1 July Y to 30 June Y+1)
#guard receiptInYear? { id := "y", year := 2026, household := { id := "y" } } (Json.mkObj [("date", Json.str "2026-06-30")]) == some false
#guard receiptInYear? { id := "y", year := 2026, household := { id := "y" } } (Json.mkObj [("date", Json.str "2026-07-01")]) == some true
#guard receiptInYear? { id := "y", year := 2026, household := { id := "y" } } (Json.mkObj [("date", Json.str "2027-06-30")]) == some true
#guard receiptInYear? { id := "y", year := 2026, household := { id := "y" } } (Json.mkObj [("date", Json.str "2027-07-01")]) == some false

end ToGlobal.FinalWages
