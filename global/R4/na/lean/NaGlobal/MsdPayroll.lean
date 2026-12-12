import NaGlobal.Social
import TaxKernel.Keys

namespace NaGlobal.MsdPayroll
open Lean TaxKernel TaxKernel.Global

structure Bands where
  firstMin : Int
  firstMax : Int
  laterMin : Int
  laterMax : Int

def year25 : Bands := ⟨300, 9000, 500, 11000⟩
def year26 : Bands := ⟨500, 11000, 500, 12500⟩

def twelfths (bands : Bands) (wages : Rat) (workers : Int := 1) : Rat :=
  let bounded := fun (floor ceiling : Int) => min ((12 * workers * ceiling : Int) : Rat) (max ((12 * workers * floor : Int) : Rat) wages)
  2 * bounded bands.firstMin bands.firstMax + 10 * bounded bands.laterMin bands.laterMax

def field (data : Json) (key : String) : Except String (Option Int) := do
  let .ok value := data.getObjVal? key | return none
  let .ok amount := value.getInt? | throw (key ++ " must be a whole nonnegative number")
  if amount < 0 then throw (key ++ " must be a whole nonnegative number")
  return some amount

def wage? : Json → Option Rat
  | .num number => some (mkRat number.mantissa (10 ^ number.exponent))
  | _ => none

def wageField (data : Json) (key : String) : Except String (Option Rat) := do
  let .ok value := data.getObjVal? key | return none
  let some amount := wage? value | throw (key ++ " must be a nonnegative NAD amount")
  if amount < 0 then throw (key ++ " must be a nonnegative NAD amount")
  return some amount

def sameWages (first second : Array Json) : Bool :=
  first.size == second.size && (first.zip second).all fun (left, right) =>
    match wage? left, wage? right with
    | some own, some other => own == other
    | _, _ => false

def registrationDate (entry : Json) : Except String (Option (Nat × Nat)) := do
  let .ok value := entry.getObjVal? TaxKernel.K.«msdRegistrationDate».name | return none
  let .ok date := value.getStr? | throw "expected the effective employee registration date"
  if (date.splitOn "-").map String.length != [4, 2, 2] then throw "expected an ISO employee registration date"
  let some (registered, month, _) := isoYmd? date | throw "invalid employee registration date"
  if registered == 0 then throw "employee registration is outside this or a preceding year"
  return some (registered, month)

def registrationMonth (year : Nat) (entry : Json) : Except String Nat := do
  let some (registered, month) ← registrationDate entry | return 0
  if registered > year then throw "employee registration is outside this or a preceding year"
  return if registered == year then month else 0

def registeredTotals (entry : Json) (registration : Nat) : Except String (Option (Array Rat)) := do
  let .ok raw := entry.getObjVal? TaxKernel.K.«allRegisteredEmployerBasicWagesByMonth».name | return none
  let .arr values := raw | throw "combined registered-employer basic wages must be an array"
  if values.size != 12 then throw "combined registered-employer basic wages must cover January through December"
  let mut totals := #[]
  for (value, index) in values.toList.zipIdx do
    let some amount := wage? value | throw "combined monthly basic wage must be a numeric NAD amount"
    if index + 1 < registration then
      if amount != 0 then throw "combined pay before first registration needs the applicable membership history"
    else if amount ≤ 0 then throw "combined monthly basic wage must be a positive NAD amount"
    totals := totals.push amount
  return some totals

def sharingBasis := "GN 198/1995 reg. 5(5)(a): contribution for an employee registered with multiple employers allocated by each employer's share of qualifying monthly remuneration"

def workerInPeriod (bands : Bands) (entry : Json) (startMonth : Except String Nat) (period : String) : Except String (Rat × Rat × Int) := do
  let some age ← field entry TaxKernel.K.«age».name | throw "each worker needs an age"
  let annual ← wageField entry "annualBasicWage"
  let registration ← startMonth
  let seasonal ← match entry.getObjVal? TaxKernel.K.«msdWorkPattern».name with
    | .error _ => pure false
    | .ok value => match value.getStr? with
      | .ok "ordinary" => pure false
      | .ok "requiredPartOfEachYear" => pure true
      | _ => throw "work pattern not classified for the monthly contribution"
  if seasonal && registration > 0 then throw "recurring seasonal work with first registration during the year needs an individual determination"
  let combined ← registeredTotals entry registration
  if combined.isSome && seasonal then throw "combined employment with seasonal work needs the applicable membership history"
  let (basic, ticks) ← match entry.getObjVal? TaxKernel.K.«basicWagesByMonth».name with
    | .ok data => do
      let .arr months := data | throw "monthly basic wages must be an array"
      if months.size != 12 then throw ("monthly basic wages must cover " ++ period)
      let mut pay : Rat := 0
      let mut bounded : Rat := 0
      for (month, index) in months.toList.zipIdx do
        let some amount := wage? month | throw "monthly basic wage must be a numeric NAD amount"
        if amount < 0 then throw (if seasonal || registration > 0 then "negative basic wage outside paid-employment scope" else "zero or negative month outside full-year paid-employment scope")
        pay := pay + amount
        if seasonal then continue
        if index + 1 < registration then
          if amount > 0 then throw "pay before the registration month needs the applicable membership history"
          continue
        if amount == 0 && combined.isNone then throw "zero or negative month outside full-year paid-employment scope"
        let floor : Rat := if index < 2 then bands.firstMin else bands.laterMin
        let ceiling : Rat := if index < 2 then bands.firstMax else bands.laterMax
        if let some totals := combined then
          let some total := totals[index]? | throw "missing combined basic wage for the month"
          if total < amount then throw "combined monthly basic wage is less than this employer's basic wage"
          bounded := bounded + min ceiling (max floor total) * amount / total
        else bounded := bounded + min ceiling (max floor amount)
      if annual.isSome && annual != some pay then throw "monthly amounts do not sum to annual basic wage"
      if seasonal && pay == 0 then throw "annual qualifying remuneration is not positive for the seasonal period"
      pure (pay, if seasonal then twelfths bands pay else 12 * bounded)
    | .error _ => do
      if combined.isSome then throw "this employer's monthly basic wages are needed for the registered-employer shares"
      if registration > 0 then throw "monthly basic wages needed for registration during the year"
      let some pay := annual | throw "annual or monthly basic wages required for each worker"
      if pay == 0 then throw "zero annual wage outside full-year paid-employment scope"
      pure (pay, twelfths bands pay)
  let gross := (← wageField entry "annualPayrollPay").getD basic
  if gross < basic then throw "payroll pay cannot be smaller than the included basic wage"
  return (gross, if age < 65 then ticks else 0, age)

def worker (year : Nat) (bands : Bands) (entry : Json) : Except String (Rat × Rat × Int) := do
  workerInPeriod bands entry (registrationMonth year entry) "January through December"

def calculate (bands : Bands) (input : CanonGlobal) : Except String (Rat × List String) := do
  let company := input.raw.getObjValD TaxKernel.K.«company».name
  let payroll ← wageField company "payroll"
  let count ← field company TaxKernel.K.«employees».name
  if let .ok stated := company.getObjVal? TaxKernel.K.«msdPayrollRegister».name then
    let .arr rows := stated | throw "payroll register must be an array"
    if count.isSome && count != some (Int.ofNat rows.size) then throw "headcount does not reconcile to the payroll register"
    let entries ← rows.toList.mapM (worker input.year bands)
    let gross := (entries.map (·.1)).sum
    if payroll.isSome && payroll != some gross then throw "total payroll does not reconcile to the register"
    if let [entry] := entries then
      let age ← field company TaxKernel.K.«singleEmployeeAge».name
      if age.isSome && age != some entry.2.2 then throw "single employee age conflicts with the register"
    let shared := rows.any fun row => (row.getObjVal? TaxKernel.K.«allRegisteredEmployerBasicWagesByMonth».name).isOk
    return ((entries.map (·.2.1)).sum, if shared then [sharingBasis] else [])
  let pay := payroll.getD 0
  if pay == 0 then return (0, [])
  let employees := count.getD 0
  if employees == 0 then throw "positive payroll without an employee count or wage register"
  if employees == 1 then
    return (if (← field company TaxKernel.K.«singleEmployeeAge».name).getD 40 < 65 then twelfths bands pay else 0, [])
  return (twelfths bands pay employees, ["2200 MSD employer: no individual wage register; estimate assumes equal basic wages throughout the calendar year for working-age employees. Monthly bands apply to each employee (GN 198/1995 regs. 1, 5, 8)"])

def notes (bands : Bands) (input : CanonGlobal) : List String :=
  match calculate bands input with
  | .ok (_, messages) => messages
  | .error reason => ["2200 MSD employer: " ++ reason ++ "; contribution not computed (GN 198/1995 regs. 1, 5, 8)"]

end NaGlobal.MsdPayroll
