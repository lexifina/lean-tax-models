import MvGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MvGlobal.RentalReceipts
open TaxKernel TaxKernel.Global Lean

private structure Receipt where
  person : Nat
  amount : Int
  withheld : Int

private def receipt (g : CanonGlobal) (record : Json) : Except String (Option Receipt) := do
  let .ok amount := (record.getObjVal? TaxKernel.K.«amount».name).bind Json.getInt? |
    throw "rent must be a whole MVR amount"
  if amount == 0 then return none
  if amount < 0 then throw "rent must not be negative"
  let person ← annualReceiptOwner g record
  checkAnnualReceiptDate g.year record
  match (record.getObjVal? TaxKernel.K.«rentalClass».name).toOption with
  | none => pure ()
  | some (.str "ordinary") => pure ()
  | some (.str "includedInOtherIncome") => return none
  | some (.str "mvCashElection") => throw "the section 28 election is not computed"
  | _ => throw "the rental classification is not computed"
  let withheld ← match (record.getObjVal? TaxKernel.K.«withheld».name).toOption with
    | none => pure 0
    | some declared => declared.getInt?
  if withheld < 0 then throw "withholding must not be negative"
  return some { person, amount, withheld }

def calculate (g : CanonGlobal) : Option (List Int) × List String :=
  if g.entity != .household then (none, []) else
  let records := ((TaxKernel.K.«incomes».arr g.raw).toList.filter (fun item => TaxKernel.K.«kind».str item == "rent")).map
    (receipt g)
  let supported := records.filterMap fun record => record.toOption.join
  let amounts := if supported.isEmpty then none else some <|
    (List.range g.household.adults.length).map fun person =>
      sumInts ((supported.filter (·.person == person)).map (·.amount))
  let notes := records.filterMap fun record => match record with
    | .error reason => some ("MV rent (Income Tax Act ss. 2, 3, 17, 28): " ++ reason)
    | .ok (some entry) => if entry.withheld > 0 then
        some "MV rent: annual PIT before any credit for source withholding"
      else none
    | .ok none => none
  (amounts, notes.eraseDups)

end MvGlobal.RentalReceipts
