import MvGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MvGlobal.BusinessReceipts
open TaxKernel TaxKernel.Global Lean

private structure Income where
  person : Nat
  profit : Int
  withheld : Int

private def income (g : CanonGlobal) (record : Json) : Except String (Option Income) := do
  let .ok profit := (record.getObjVal? TaxKernel.K.«amount».name).bind Json.getInt? |
    throw "net business income must be a whole MVR amount"
  if profit == 0 then return none
  if profit < 0 then throw "a separate business loss is not computed"
  let person ← annualReceiptOwner g record
  checkAnnualReceiptDate g.year record
  let withheld ← match (record.getObjVal? TaxKernel.K.«withheld».name).toOption with
    | none => pure 0
    | some declared => declared.getInt?
  if withheld < 0 then throw "withholding must not be negative"
  return some { person, profit, withheld }

def calculate (g : CanonGlobal) : Option (List Int) × List String :=
  if g.entity != .household then (none, []) else
  let records := ((TaxKernel.K.«incomes».arr g.raw).toList.filter (fun item => TaxKernel.K.«kind».str item == "selfEmployment")).map
    (income g)
  let supported := records.filterMap fun record => record.toOption.join
  let profits := if supported.isEmpty then none else some <|
    (List.range g.household.adults.length).map fun person =>
      sumInts ((supported.filter (·.person == person)).map (·.profit))
  let notes := records.filterMap fun record => match record with
    | .error reason => some ("MV business income (Income Tax Act ss. 2, 3, 13, 17): " ++ reason)
    | .ok (some entry) => if entry.withheld > 0 then
        some "MV business income: annual PIT before any credit for source withholding"
      else none
    | .ok none => none
  (profits, notes.eraseDups)

end MvGlobal.BusinessReceipts
