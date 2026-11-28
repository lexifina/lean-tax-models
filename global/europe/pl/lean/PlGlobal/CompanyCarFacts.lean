import PlGlobal.LegalFacts
import TaxKernel.Global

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
  let fuel := strField car "fuelType"
  let lowPower := (SharedFacts.getNumber (car.getObjValD "enginePowerKw")).any
    (fun power => SharedFacts.numberLE power (.fromInt 60))
  if lowPower || fuel == "electric" || fuel == "hydrogen" then 250 else 400

/-- A whole calendar month gets the statutory monthly amount. A partial
month gets 1/30 for each day. Payments are applied to their own period. -/
def periodNumerator (monthly : Int) (period : Json) : Int :=
  let units := if boolField period "wholeMonth" then 30 else intField period "days"
  pos (monthly * units - 30 * intField period "employeePayment")

def evaluate (year : Int) (adult : Json) : Result :=
  let car := adult.getObjValD "companyCar"
  if car == .null then { state := .absent } else
  let v := SharedFacts.validateRecord shape car year "adult.companyCar"
  if v.issues.any (·.kind == "invalid") then { state := .invalid, issues := v.issues }
  else if !v.issues.isEmpty then { state := .unknown, issues := v.issues }
  else if ((arrField car "privateUseMonths").toList.any (fun period =>
      !boolField period "wholeMonth" && intField period "days" ==
        SharedFacts.daysInMonth year (intField period "month"))) then
    { state := .invalid, issues := SharedFacts.issue "adult.companyCar.privateUseMonths"
        "all calendar days require wholeMonth=true" "invalid" }
  else if year != 2025 && year != 2026 then
    { state := .unknown, issues := SharedFacts.issue "year" "dated statutory scope is 2025 and 2026" "unknown" }
  else
    { state := .valued,
      numerator := ((arrField car "privateUseMonths").toList.map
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
      [("path", toJson i.path), ("kind", toJson i.kind), ("message", toJson i.message)])),
    ("statute", toJson statute)]

/-- Health Act art. 83 ust. 1, 2b: month-specific cap facts are complete when
there is no other employment pay and each of the twelve months has the same
whole-month car benefit with no employee payment. -/
def fullYearCarOnly (a : Json) : Bool :=
  let periods := (arrField (a.getObjValD "companyCar") "privateUseMonths").toList
  intField a "wages" == 0 && intField a "employerHousingValue" == 0 &&
    intField a "employeeShareBenefit" == 0 && intField a "companyCarListPrice" == 0 &&
    intField a "terminationPayment" == 0 && intField a "employerPensionContribution" == 0 &&
    periods.length == 12 && periods.all (fun p => boolField p "wholeMonth" && intField p "employeePayment" == 0)

/-- Employment view adding the statutory annual value (in whole PLN) to each adult's wages
when `adult.companyCar` is present and valid. -/
def carView (year : Int) (g : CanonGlobal) : Except String (Option CanonGlobal) := do
  let adults := (arrField g.household.raw "adults").toList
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
      let next := a.setObjVal! "wages" (toJson (intField a "wages" + vZl))
      let next := if fullYearCarOnly a then next.setObjVal! "plHealth83MonthlyCarOnly" (.bool true) else next
      revised := revised ++ [next]
  let hh := g.household.raw.setObjVal! "adults" (.arr revised.toArray)
  match parseCanon hh with
  | .error e => throw e
  | .ok c =>
    let updated : CanonGlobal := { g with household := c, raw :=
      if (g.raw.getObjVal? "household").isOk then g.raw.setObjVal! "household" hh else hh }
    return some updated

#guard roundZl 90000 == 3000
#guard roundZl 144000 == 4800
#guard roundZl 250 == 8
#guard roundZl 500 == 17

end PlGlobal.CompanyCarFacts
