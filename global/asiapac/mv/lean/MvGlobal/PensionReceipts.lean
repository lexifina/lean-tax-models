import MvGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MvGlobal.PensionReceipts
open TaxKernel TaxKernel.Global Lean

private structure Receipt where
  person : Nat
  taxable : Int

private def receipt (g : CanonGlobal) (record : Json) : Except String (Option Receipt) := do
  let .ok amount := (record.getObjVal? TaxKernel.K.«amount».name).bind Json.getInt? |
    throw "the pension must be a whole MVR amount"
  if amount == 0 then return none
  if amount < 0 then throw "the pension amount must not be negative"
  let person ← annualReceiptOwner g record
  checkAnnualReceiptDate g.year record
  match TaxKernel.K.«pensionClass».str record with
  | "mvPensionAct" => return some { person, taxable := 0 }
  | "privateEmployerPension" =>
    let foreign := (record.getObjVal? TaxKernel.K.«foreign».name).toOption
    if (record.getObjVal? TaxKernel.K.«payerResident».name).toOption != some (.bool true) ||
        (foreign.isSome && foreign != some (.bool false)) then
      throw "identify the private pension payer as resident in Maldives"
    let withheld := (record.getObjVal? TaxKernel.K.«withheld».name).toOption
    if withheld.isSome && withheld != some (toJson (0 : Int)) then
      throw "withheld tax on a pension payment is not computed"
    return some { person, taxable := amount }
  | _ => throw "identify the payment as a Pension Act receipt or a periodic private employer pension"

def calculate (g : CanonGlobal) : Option (List Int) × List String :=
  if g.entity != .household then (none, []) else
  let records := ((TaxKernel.K.«incomes».arr g.raw).toList.filter (fun item => TaxKernel.K.«kind».str item == "pension")).map
    (receipt g)
  let supported := records.filterMap fun record => record.toOption.join
  let amounts := if supported.isEmpty then none else some <|
    (List.range g.household.adults.length).map fun person =>
      sumInts ((supported.filter (·.person == person)).map (·.taxable))
  let notes := records.filterMap fun record => match record with
    | .error reason => some ("MV pension receipts (Income Tax Act ss. 3, 11, 12): " ++ reason)
    | _ => none
  (amounts, notes.eraseDups)

end MvGlobal.PensionReceipts
