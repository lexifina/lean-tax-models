import TaxKernel.Global2.MultiYear
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LrGlobal.Dividends
open Lean TaxKernel TaxKernel.Global

def ordinaryPayer (facts : Json) : Bool := ["company", "bank"].contains (TaxKernel.K.«payer».str facts)

def assess (facts : CanonGlobal) (resident : Nat → Bool) (line : Json) : Except String (Option Income) := do
  let income := parseIncome line
  if income.kind != .dividend then return none
  let amount := TaxKernel.K.«amount».int line (-1)
  if amount < 0 then throw "give a nonnegative gross dividend payment"
  if amount == 0 then return none
  if facts.household.dividends != 0 then throw "both aggregate dividends and dividend records supplied"
  if ((line.getObjVal? TaxKernel.K.«person».name).isOk && TaxKernel.K.«person».int line (-1) < 0) ||
      income.person >= facts.household.adults.length then throw "recipient is not a household adult"
  if !resident income.person then throw "nonresident recipient"
  if income.foreign || !TaxKernel.K.«payerResident».bool line true then throw "foreign dividend treatment is not computed"
  if (line.getObjVal? TaxKernel.K.«payer».name).isOk && !ordinaryPayer line then
    throw "payer is not a company or bank"
  if (line.getObjVal? TaxKernel.K.«date».name).isOk then
    let some (year, _, _) := isoYmd? (TaxKernel.K.«date».str line) | throw "receipt date is unreadable"
    if year != facts.year then throw "receipt date is outside the tax year"
  return some income

def aggregate (facts : CanonGlobal) (resident : Nat → Bool) (lines : List Json) : Option Income := do
  if facts.household.dividends <= 0 || facts.household.adults.length != 1 || !resident 0 then failure
  let incomePayers ← (facts.raw.getObjVal? TaxKernel.K.«incomePayers».name).toOption
  let payer ← (incomePayers.getObjVal? TaxKernel.K.«dividends».name).toOption
  if !ordinaryPayer payer || !TaxKernel.K.«payerResident».bool payer then none
  else if lines.any (fun line =>
      (parseIncome line).kind == .dividend && TaxKernel.K.«amount».int line (-1) != 0) then none
  else some { kind := .dividend, amount := facts.household.dividends }

def assessments (facts : CanonGlobal) (resident : Nat → Bool) : List (Except String (Option Income)) :=
  if facts.entity == .company then [] else
    let lines := (TaxKernel.K.«incomes».arr facts.raw).toList
    .ok (aggregate facts resident lines) :: lines.map (assess facts resident)

def taxable (facts : CanonGlobal) (resident : Nat → Bool) : List Int :=
  let receipts := (assessments facts resident).filterMap fun result => result.toOption.join
  facts.household.adults.zipIdx.map fun (_, owner) =>
    isum (receipts.filterMap fun income => if income.person == owner then some income.amount else none)

def notes (facts : CanonGlobal) (resident : Nat → Bool) : List String :=
  (assessments facts resident).filterMap fun result => match result with
    | .error reason => some ("1100 Dividend payment: not computed: " ++ reason)
    | .ok (some income) => if income.withheld != 0 then
        some "1100 Dividend withholding credit and refund: not computed (LRC s. 905(k))" else none
    | .ok none => none

end LrGlobal.Dividends
