import MvGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MvGlobal.ForeignDividends
open TaxKernel TaxKernel.Global Lean

private def value (record : Json) (field : String) : Option Json :=
  (record.getObjVal? field).toOption

private structure Dividend where
  person : Nat
  taxable : Int
  withheld : Int

private def dividend (g : CanonGlobal) (record : Json) : Except String (Option Dividend) := do
  if TaxKernel.K.«kind».str record != "dividend" then return none
  let payerResident := value record "payerResident"
  if payerResident == some (.bool true) then return none
  if payerResident.isNone && !TaxKernel.K.«foreign».bool record then return none
  let amount := (record.getObjVal? TaxKernel.K.«amount».name).bind Json.getInt?
  if amount.toOption == some 0 then return none
  if payerResident != some (.bool false) || TaxKernel.K.«payer».str record != "company" then
    throw "the payer must be identified as a nonresident company"
  let person ← annualReceiptOwner g record
  checkAnnualReceiptDate g.year record
  let .ok gross := amount | throw "the gross dividend must be a whole MVR amount"
  if gross < 0 then throw "the gross dividend must not be negative"
  let alreadyIncluded ← match value record "previouslyAttributedCfeIncome" with
    | none => pure 0
    | some declared => declared.getInt?
  if alreadyIncluded < 0 || alreadyIncluded > gross then
    throw "prior inclusion under s. 70 must be between zero and the dividend"
  let withheld ← match value record "withheld" with
    | none => pure 0
    | some declared => declared.getInt?
  if withheld < 0 then throw "foreign withholding must not be negative"
  return some { person, taxable := gross - alreadyIncluded, withheld }

def calculate (g : CanonGlobal) : Option (List Int) × List String :=
  if g.entity != .household then (none, []) else
  let records := (TaxKernel.K.«incomes».arr g.raw).toList.map (dividend g)
  let supported := records.filterMap fun record => record.toOption.join
  let amounts := if supported.isEmpty then none else some <|
    (List.range g.household.adults.length).map fun person =>
      sumInts ((supported.filter (·.person == person)).map (·.taxable))
  let notes := records.filterMap fun record => match record with
    | .error reason => some ("MV foreign dividends (Income Tax Act ss. 2, 3, 12, 70): " ++ reason)
    | .ok (some entry) => if entry.withheld > 0 then
        some "MV foreign dividends: PIT before foreign tax credit; credit under s. 72 is not computed"
      else none
    | .ok none => none
  (amounts, notes.eraseDups)

end MvGlobal.ForeignDividends
