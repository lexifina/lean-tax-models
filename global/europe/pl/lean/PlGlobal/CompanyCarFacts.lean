import PlGlobal.LegalFacts
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Poland: explicit employer-provided car facts, PIT Act art. 12(2a)-(2c).
Sources: Dz.U. 2025 poz. 163 and Dz.U. 2026 poz. 592, official Sejm text;
SUS Dz.U. 2025 poz. 350 art. 18 ust. 1, art. 4 pkt 9; Zdrowotna Dz.U. 2025 poz. 1461 art. 81 ust. 1;
Ordynacja podatkowa art. 63 § 1.
The shared shape follows W7 INTERFACES.md. A value is kept in thirtieths
of PLN, so partial-month calculations do not lose fractions. -/
namespace PlGlobal.CompanyCarFacts
open Lean TaxKernel TaxKernel.Global

def periodShape : SharedFacts.Shape :=
  .object
    [("month", .integer (some 1) (some 12)),
     ("days", .integer (some 0) (some 31)),
     ("wholeMonth", .boolean),
     ("employeePayment", .integer (some 0) none)]
    ["month", "days", "wholeMonth", "employeePayment"] [] [] true

def shape : SharedFacts.Shape :=
  .object
    [("enginePowerKw", .number (some 0) none),
     ("fuelType", .string ["petrol", "diesel", "electric", "hydrogen", "other"]),
     ("privateUseMonths", .array periodShape 1 12 (some "month"))]
    ["enginePowerKw", "fuelType", "privateUseMonths"] [] [] false

inductive State where
  | absent | invalid | unknown | valued
  deriving BEq, Repr

structure Result where
  state : State
  /-- Exact benefit in PLN / 30. A zero is a value only in state `valued`. -/
  numerator : Int := 0
  issues : List SharedFacts.Issue := []
  deriving Repr

def statute : String :=
  "PIT Act art. 12(2a)-(2c), DU 2025 poz. 163 and DU 2026 poz. 592"

/-- Called only after the complete record passes the shared shape check. -/
def monthlyAmount (car : Json) : Int :=
  let fuel := TaxKernel.K.«fuelType».str car
  let lowPower := (SharedFacts.getNumber (car.getObjValD TaxKernel.K.«enginePowerKw».name)).any
    (fun power => SharedFacts.numberLE power (.fromInt 60))
  if lowPower || fuel == "electric" || fuel == "hydrogen" then 250 else 400

/-- A whole calendar month gets the statutory monthly amount. A partial
month gets 1/30 for each day. Payments are applied to their own period. -/
def periodNumerator (monthly : Int) (period : Json) : Int :=
  let units := if TaxKernel.K.«wholeMonth».bool period then 30 else TaxKernel.K.«days».int period
  pos (monthly * units - 30 * TaxKernel.K.«employeePayment».int period)

def evaluate (year : Int) (adult : Json) : Result :=
  let car := adult.getObjValD TaxKernel.K.«companyCar».name
  if car == .null then { state := .absent } else
  let v := SharedFacts.validateRecord shape car year "adult.companyCar"
  if v.issues.any (·.kind == .invalid) then { state := .invalid, issues := v.issues }
  else if !v.issues.isEmpty then { state := .unknown, issues := v.issues }
  else if ((TaxKernel.K.«privateUseMonths».arr car).toList.any (fun period =>
      !TaxKernel.K.«wholeMonth».bool period && TaxKernel.K.«days».int period ==
        SharedFacts.daysInMonth year (TaxKernel.K.«month».int period))) then
    { state := .invalid, issues := SharedFacts.issue "adult.companyCar.privateUseMonths"
        "all calendar days require wholeMonth=true" .invalid }
  else if year != 2025 && year != 2026 then
    { state := .unknown, issues := SharedFacts.issue "year" "dated statutory scope is 2025 and 2026" .unknown }
  else
    { state := .valued,
      numerator := ((TaxKernel.K.«privateUseMonths».arr car).toList.map
        (periodNumerator (monthlyAmount car))).foldl (· + ·) 0 }

/-- Ordynacja podatkowa art. 63 § 1: half-up rounding of `numerator / 30` to whole PLN. -/
def roundZl (numerator : Int) : Int := (2 * numerator + 30) / 60

def Result.json (r : Result) : Json :=
  let state := match r.state with
    | .absent => "absent" | .invalid => "invalid" | .unknown => "unknown" | .valued => "valued"
  Json.mkObj [("state", toJson state),
    ("benefitNumerator", if r.state == .valued then toJson r.numerator else .null),
    ("benefitDenominator", if r.state == .valued then toJson (30 : Int) else .null),
    ("unit", toJson "PLN"),
    ("issues", toJson (r.issues.map fun i => Json.mkObj
      [("path", toJson i.path), ("kind", toJson i.kind.name), ("message", toJson i.message)])),
    ("statute", toJson statute)]

/-- Health Act art. 83 ust. 1, 2b: month-specific cap facts are complete when
there is no other employment pay and each of the twelve months has the same
whole-month car benefit with no employee payment. -/
def fullYearCarOnly (a : Json) : Bool :=
  let periods := (TaxKernel.K.«privateUseMonths».arr (a.getObjValD TaxKernel.K.«companyCar».name)).toList
  TaxKernel.K.«wages».int a == 0 && TaxKernel.K.«employerHousingValue».int a == 0 &&
    TaxKernel.K.«employeeShareBenefit».int a == 0 && TaxKernel.K.«companyCarListPrice».int a == 0 &&
    TaxKernel.K.«terminationPayment».int a == 0 && TaxKernel.K.«employerPensionContribution».int a == 0 &&
    periods.length == 12 && periods.all (fun p => TaxKernel.K.«wholeMonth».bool p && TaxKernel.K.«employeePayment».int p == 0)

/-- Employment view adding the statutory annual value (in whole PLN) to each adult's wages
when `adult.companyCar` is present and valid. -/
def carView (year : Int) (g : CanonGlobal) : Except String (Option CanonGlobal) := do
  let adults := (TaxKernel.K.«adults».arr g.household.raw).toList
  if adults.all (fun a => (evaluate year a).state == .absent) then return none
  let mut revised : List Json := []
  for a in adults do
    let r := evaluate year a
    match r.state with
    | .absent => revised := revised ++ [a]
    | .invalid => throw "invalid adult.companyCar facts"
    | .unknown => throw "incomplete or out-of-scope adult.companyCar facts"
    | .valued =>
      let vZl := roundZl r.numerator
      let next := a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + vZl))
      let next := if fullYearCarOnly a then next.setObjVal! TaxKernel.K.«plHealth83MonthlyCarOnly».name (.bool true) else next
      revised := revised ++ [next]
  let hh := g.household.raw.setObjVal! TaxKernel.K.«adults».name (.arr revised.toArray)
  match parseCanon hh with
  | .error e => throw e
  | .ok c =>
    let updated : CanonGlobal := { g with household := c, raw :=
      if (g.raw.getObjVal? TaxKernel.K.«household».name).isOk then g.raw.setObjVal! TaxKernel.K.«household».name hh else hh }
    return some updated

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard roundZl 90000 == 3000
#guard roundZl 144000 == 4800
#guard roundZl 250 == 8
#guard roundZl 500 == 17

end PlGlobal.CompanyCarFacts
