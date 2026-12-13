import TaxKernel.Global2
import MhGlobal.FoodEntry
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.HealthFund
open Lean TaxKernel TaxKernel.Global

def name := "Health Fund contributions"

inductive Coverage where
  | ordinary
  | excluded
  | unknown (reason : String)

def coverage (record : Json) : Coverage :=
  if (record.getObjVal? TaxKernel.K.«healthFundExcluded».name).isOk && (jsonBool? record "healthFundExcluded").isNone then
    .unknown "statutory exclusion status unreadable"
  else if TaxKernel.K.«healthFundExcluded».bool record then .excluded
  else if (TaxKernel.K.«home».str record).toUpper == "MH" then .ordinary
  else .unknown "an established and maintained MH abode, or coverage of a domiciled nonresident citizen who elected it, is not established"

def casualKey := "casualWageEngagement"

def casualPresent (record : Json) : Bool :=
  (record.getObjVal? casualKey).toOption.any fun value => value != Json.null && value != Json.mkObj []

def quarterValues (facts : Json) : Except String (List Int) :=
  ["q1", "q2", "q3", "q4"].mapM fun label => do
    let value ← (← facts.getObjVal? label).getInt?
    if value < 0 then throw "negative quarterly earnings" else pure value

def otherWages (facts : Json) (wages : Int) : Except String (Int × List Int) := do
  let cash ← (← facts.getObjVal? TaxKernel.K.«cashPay».name).getInt?
  if cash <= 0 || cash > wages then throw "positive employee cash pay within recorded wages is required"
  let ordinary ← match facts.getObjVal? TaxKernel.K.«otherCoveredWages».name with
    | .ok value => quarterValues value
    | .error _ => pure [0, 0, 0, 0]
  if cash + sumInts ordinary != wages then throw "the casual payment and other covered wages must reconcile to recorded wages"
  return (cash, ordinary)

def casualQuarter (year : Nat) (facts : Json) (retirement : Bool) : Except String (Nat × Bool) := do
  let first := TaxKernel.K.«firstDay».str facts
  let last := TaxKernel.K.«lastDay».str facts
  let payment := TaxKernel.K.«paidOn».str facts
  if ![first,last,payment].all (FoodEntry.validDate year) || first > last || first.take 7 != last.take 7 then
    throw "one complete continuous engagement in one calendar month of the rule year is required"
  let month := ((last.splitOn "-")[1]?.getD "").toNat?.getD 0
  let payMonth := ((payment.splitOn "-")[1]?.getD "").toNat?.getD 0
  if payment < last || (month-1)/3 != (payMonth-1)/3 then throw "a payment in the same quarter on or after the end of work is required"
  if (TaxKernel.K.«workCountry».str facts).toUpper != "MH" || TaxKernel.K.«capacity@text».str facts != "employee" then
    throw "the worker's domestic employee pay is not established; fares, owner receipts or a contractor fee alone do not establish the fund wage base"
  let service := TaxKernel.K.«service».str facts
  if !["ordinary", "roadTaxi", "waterTaxi"].contains service then throw "ordinary non-domestic employment or a paid road/water taxi employee must be identified"
  let startDay := ((first.splitOn "-")[2]?.getD "").toNat?.getD 0
  let endDay := ((last.splitOn "-")[2]?.getD "").toNat?.getD 0
  if endDay-startDay+1 > 7 || (retirement && service != "ordinary") then return ((payMonth-1)/3, true)
  let some inBusiness := jsonBool? facts "inEmployerBusiness" | throw "whether the short casual work was in the employer's trade or business is required"
  return ((payMonth-1)/3, inBusiness)

def casualProjection (year : Nat) (record : Json) (wages : Int) (retirement : Bool) : Json × Option String := Id.run do
  if !casualPresent record then return (record, none)
  let key := if retirement then "retirementFundQuarterlyEarnings" else "healthFundQuarterlyEarnings"
  let facts := record.getObjValD casualKey
  let stated := (record.getObjVal? key).toOption
  let unknown := fun (reason : String) => (if stated.isSome then record else record.setObjVal! key Json.null, some reason)
  let .ok (cash, ordinary) := otherWages facts wages | return unknown "pay does not reconcile to the full year; supply the other quarterly wages or a separately established fund base"
  let result := casualQuarter year facts retirement
  let amounts := match result with
    | .ok (quarter, true) => ordinary.zipIdx.map fun (amount, index) => if index == quarter then amount + cash else amount
    | _ => ordinary
  let computed := Json.mkObj ((["q1", "q2", "q3", "q4"] : List String).zip (amounts.map toJson))
  if let some supplied := stated then
    if let .error reason := result then return (record, some reason)
    if (quarterValues supplied).toOption != some amounts then
      return (record.setObjVal! key Json.null, some "the separately declared quarterly fund earnings conflict with the wage record; the fund amount is not determined")
  match result with
  | .ok _ => return (record.setObjVal! key computed, none)
  | .error reason => return (record.setObjVal! key computed, some reason)

def casualScope (g : CanonGlobal) : List String := if g.entity != .household then [] else
  g.household.adults.zipIdx.flatMap fun (worker, index) => Id.run do
    let record := adultJson g index
    if !casualPresent record || worker.wages <= 0 then return []
    let retirement := (casualProjection g.year record worker.wages true).2
    let health := (casualProjection g.year record worker.wages false).2
    let note := fun (fund reason : String) => s!"Casual wages, adult {index+1}, {fund}: {reason}. An unresolved payment is not a finding of exemption; only independently established amounts are included."
    return (retirement.map (note "retirement (§§103,162)")).toList ++ (health.map (note "Health Fund (§202)")).toList


def coveredWages (year : Nat) (original : Json) (wages : Int) : Except String Int :=
  let record := (casualProjection year original wages false).1
  match record.getObjVal? TaxKernel.K.«healthFundQuarterlyEarnings».name with
  | .error _ => .ok (min (pos wages) (4 * 5000))
  | .ok quarters@(.obj _) => do
    let amounts ← ["q1", "q2", "q3", "q4"].mapM fun label => do
      let amount ← ((← quarters.getObjVal? label).getInt?)
      if amount < 0 then throw "negative quarter" else pure amount
    if sumInts amounts > wages then throw "quarterly eligible wages exceed reported wages"
    pure (sumInts (amounts.map (min 5000)))
  | _ => .error "expected four quarters of eligible wages"

def contribution (earnings : Int) := divR .down (35 * earnings) 1000

/-- L057 (reviewer D16 2026-12-12): the typed identity of the Health Fund family (2025 and 2026: `family26 := family25`);
WageIncome.wrap picks it by this, not by its name -/
def familyId : FamilyId := ⟨"MhGlobal.HealthFund.family"⟩

def family25 : Family :=
  { name, id := some familyId, covers := [.sscEmployee, .sscEmployer], run := fun _ g _ =>
      if g.entity != .household then [] else
      g.household.adults.zipIdx.flatMap fun (adult, index) =>
        if adult.wages ≤ 0 then [] else
        let record := adultJson g index
        match coverage record, coveredWages g.year record adult.wages with
        | .ordinary, .ok amount =>
          let event := s!"adult {index + 1}"
          [charge .sscEmployee "Health Fund employee contribution" adult.wages (fun _ => amount) contribution
             (event := event) (level := .social) (statute := "7 MIRC ch. 2 §§202(h),(k),(kk), 204, 216"),
           charge .sscEmployer "Health Fund employer contribution" adult.wages (fun _ => amount) contribution
             (event := event) (level := .social) (bearer := .employer)
             (statute := "7 MIRC ch. 2 §§202(h),(k),(kk), 204, 217")]
        | _, _ => [] }

def notes25 (g : CanonGlobal) : List String :=
  if g.entity == .company then
    if g.company.payroll > 0 then ["Health Fund: aggregate payroll does not establish each worker's coverage or quarterly earnings"] else []
  else g.household.adults.zipIdx.flatMap fun (adult, index) =>
    if adult.wages ≤ 0 && adult.selfEmployment == 0 then [] else
    match coverage (adultJson g index) with
    | .excluded => []
    | .unknown reason => [s!"Health Fund, adult {index + 1}: {reason}"]
    | .ordinary =>
      (if adult.wages > 0 && (coveredWages g.year (adultJson g index) adult.wages).isOk == false then
        [s!"Health Fund, adult {index + 1}: four valid quarterly eligible wage amounts within the reported wages are required"] else []) ++
      (if adult.selfEmployment != 0 then
        [s!"Health Fund, adult {index + 1}: self-employed quarterly gross receipts or highest-paid worker's earnings not established"] else [])

def family26 := family25
def notes26 := notes25

end MhGlobal.HealthFund
