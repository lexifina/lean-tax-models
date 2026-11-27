import TaxKernel.Global2.MultiYear

namespace LrGlobal.Pensions
open Lean TaxKernel TaxKernel.Global

def assess (adultCount : Nat) (resident : Nat → Bool) (line : Json) : Except String (Option (Nat × Int)) := do
  let income := parseIncome line
  if income.kind != .pension then return none
  let amount := intField line "amount" (-1)
  if amount < 0 then throw "give a nonnegative gross pension payment"
  if amount == 0 then return none
  if ((line.getObjVal? "person").isOk && intField line "person" (-1) < 0) || income.person >= adultCount then
    throw "recipient is not a household adult"
  if !resident income.person then throw "nonresident recipient"
  if income.foreign || !boolField line "payerResident" true then throw "foreign pension treatment is not computed"
  if !(["bank", "company", "individual"].contains (strField line "payer")) then
    throw "identify an ordinary private payer; statutory or unclassified benefits are not assessed"
  if income.withheld != 0 then throw "pension withholding credit is not computed"
  return some (income.person, amount)

def assessments (facts : CanonGlobal) (resident : Nat → Bool) : List (Except String (Option (Nat × Int))) :=
  if facts.entity == .company then [] else
    (arrField facts.raw "incomes").toList.map (assess facts.household.adults.length resident)

def taxable (facts : CanonGlobal) (resident : Nat → Bool) : List Int :=
  let receipts := (assessments facts resident).filterMap fun result => result.toOption.join
  facts.household.adults.zipIdx.map fun (_, owner) =>
    isum (receipts.filterMap fun (recipient, amount) => if recipient == owner then some amount else none)

def notes (facts : CanonGlobal) (resident : Nat → Bool) : List String :=
  (assessments facts resident).filterMap fun result => match result with
    | .error reason => some ("1100 Pension payment: not computed: " ++ reason)
    | .ok _ => none

end LrGlobal.Pensions
