import LsGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LsGlobal.PrivateInterest

open Lean TaxKernel TaxKernel.Global

structure Allocation where
  owned : List Int
  notes : List String := []
  active : Bool := false

def marker := "__lsRoutedPrivateInterest"

def minimumNote := "Only ordinary income tax is computed on the allocated private interest (Income Tax Act, sections 13, 17 and 20); the section 16 minimum chargeable income is not assessed."

def permitted (facts : Json) (key : String) (values : List Json) : Bool :=
  match facts.getObjVal? key with
  | .error _ => true
  | .ok value => values.contains value

def individualDebtor (facts : Json) : Bool :=
  facts.getObjValD TaxKernel.K.«payer».name == .str "individual" && facts.getObjValD TaxKernel.K.«payerResident».name == .bool true

def residentAdult (entity : CanonGlobal) (person : Nat) : Bool := Id.run do
  let some adult := entity.household.adults[person]? | return false
  let facts := (TaxKernel.K.«adults».arr entity.household.raw)[person]?.getD .null
  return adult.age ≥ 18 && permitted facts "age" [toJson adult.age] &&
    [entity.raw, entity.household.raw, facts].all (fun level =>
      permitted level "resident" [.bool true] && permitted level "residence" [.str "LS"] &&
      permitted level "entityKind" [.str "household", .str "individual"] && permitted level "trustee" [.bool false])

def receiptInYear (facts : Json) (year : Nat) : Bool :=
  match facts.getObjVal? TaxKernel.K.«date».name with
  | .error _ => true
  | .ok (.str text) => Id.run do
    let [ys, ms, ds] := text.splitOn "-" | return false
    let some key := dateKey? text | return false
    let calendarYear := key / 10000
    let month := key / 100 % 100
    let days := #[31, if isLeapYear calendarYear then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    return ys.length == 4 && ms.length == 2 && ds.length == 2 && key % 100 ≤ days[month - 1]! &&
      year * 10000 + 401 ≤ key && key < (year + 1) * 10000 + 401
  | _ => false

def addReceipt (entity : CanonGlobal) (year : Nat) (allocation : Allocation) (facts : Json)
    (amount : Int) (person : Option Nat) (label : String) : Allocation := Id.run do
  if amount == 0 then return allocation
  let privatePayer := individualDebtor facts
  let result := { allocation with active := allocation.active || privatePayer }
  let unresolved := fun (reason : String) => {result with notes := result.notes ++
    [s!"{label}: interest of M{amount} is not included in ordinary income tax: {reason}."]}
  if !privatePayer then return unresolved "the payer or the statutory treatment of the receipt is not established here"
  if amount < 0 then return unresolved "an adjustment cannot be assigned to its original assessment"
  if !receiptInYear facts year then return unresolved "the receipt date is outside the assessment year or invalid"
  if !permitted facts "foreign" [.bool false] || !permitted facts "withheld" [toJson (0 : Int)] then
    return unresolved "source or collection falls outside this private-loan assessment"
  let some index := person | return unresolved "the creditor's share is not identified"
  if !residentAdult entity index then return unresolved "an eligible resident adult creditor is not established"
  return {result with owned := result.owned.modify index (· + amount)}

def allocate (year : Nat) (entity : CanonGlobal) : Allocation := Id.run do
  let mut result : Allocation := {owned := List.replicate entity.household.adults.length 0}
  if entity.entity != .household || TaxKernel.K.«year».nat entity.raw year != year then return result
  let facts := (entity.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  result := addReceipt entity year result facts entity.household.interest
    (if entity.household.adults.length == 1 then some 0 else none) "Household aggregate"
  let records := TaxKernel.K.«incomes».arr entity.raw
  for (receipt, index) in entity.incomes.zipIdx do
    if receipt.kind == .interest then
      let raw := records[index]?.getD .null
      let identified := raw.getObjValD TaxKernel.K.«person».name == toJson receipt.person ||
        ((raw.getObjVal? TaxKernel.K.«person».name).isOk == false && entity.household.adults.length == 1)
      let person := if identified then some receipt.person else none
      result := addReceipt entity year result raw receipt.amount person s!"Income record {index + 1}"
  return result

def routed (household : HouseholdLine) (allocation : Allocation) : HouseholdLine :=
  if allocation.active then {household with raw := household.raw.setObjVal! marker (toJson allocation.owned)}
  else match household.raw with
    | .obj fields => if fields.contains marker then {household with raw := .obj (fields.erase marker)} else household
    | _ => household

def ordinary (schedule : Schedule) (personTax : Int → Int) (household : HouseholdLine) (previous : Json) : Json := Id.run do
  let .ok (.arr raw) := household.raw.getObjVal? marker | return previous
  let .ok amounts := fromJson? (α := List Int) (.arr raw) | return previous
  if amounts.length != household.adults.length then return previous
  let share := fun (value : Int) (index : Nat) => if amounts.length == 1 then value
    else if index == 0 then half1 value else half2 value
  let bases := (household.adults.zip amounts).zipIdx.map fun ((adult, interest), index) =>
    pos (adult.wages + adult.selfEmployment + adult.pension + share household.rentalIncome index +
      interest - share household.pensionContributions index)
  let detail := ((previous.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«taxableIncome».name (toJson bases.sum)).setObjVal!
    TaxKernel.K.«taxBeforeCredits».name (toJson (bases.map (schedule.tax Rule.unitDown)).sum)
  let detail := detail.setObjVal! TaxKernel.K.«ordinaryPrivateInterestByAdult».name (toJson amounts)
  return (previous.setObjVal! TaxKernel.K.«incomeTax».name (toJson (bases.map personTax).sum)).setObjVal! TaxKernel.K.«detail».name detail

def wrap (model : GlobalModel) : GlobalModel := Id.run do
  let some year := (some model.year) | return model
  let some (schedule, personTax) := (match year with
    | 2025 => some (LsTax.sched, LsTax.personTax)
    | 2026 => some (LsTax26.sched, LsTax26.personTax)
    | _ => none) | return model
  return {model with
    route := fun entity => routed (model.route entity) (allocate year entity)
    pit := fun args household => ordinary schedule personTax household (model.pit args household)
    unsupported := fun args entity =>
      let base := model.unsupported args entity
      let result := allocate year entity
      if result.active then base ++ result.notes ++ (if result.owned.any (· > 0) then [minimumNote] else []) else base }

/- Year of assessment = 12 months ending 31 March (ITA 1993 s. 3 "year of assessment"); model year y = 1 Apr y .. 31 Mar y+1. -/
-- provenance: statute (ITA 1993 s. 3 year of assessment ending 31 March; calendar validity by hand)
#guard receiptInYear (Json.mkObj [("date", Json.str "2026-04-01")]) 2026 = true
-- provenance: statute (ITA 1993 s. 3: 31 March 2027 is the last day of year 2026/27)
#guard receiptInYear (Json.mkObj [("date", Json.str "2027-03-31")]) 2026 = true ∧ receiptInYear (Json.mkObj [("date", Json.str "2026-03-31")]) 2026 = false ∧ receiptInYear (Json.mkObj [("date", Json.str "2027-04-01")]) 2026 = false
-- provenance: independent (calendar: 2028 leap, 2027 not; April has 30 days)
#guard receiptInYear (Json.mkObj [("date", Json.str "2028-02-29")]) 2027 = true ∧ receiptInYear (Json.mkObj [("date", Json.str "2027-02-29")]) 2026 = false ∧ receiptInYear (Json.mkObj [("date", Json.str "2026-04-31")]) 2026 = false ∧ receiptInYear (Json.mkObj [("date", Json.str "2026-12-31")]) 2026 = true

end LsGlobal.PrivateInterest
