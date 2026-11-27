import MvTax.Legacy
import TaxKernel.Global

namespace MvGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model, unchanged (`ofCountry`). -/
def base : GlobalModel := GlobalModel.ofCountry MvTax.country

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : Canon) : Int := jsonIncomeTax (base.pit args c)

def annualReceiptOwner (g : CanonGlobal) (record : Json) : Except String Nat := do
  let adults := arrField g.household.raw "adults"
  let person ← match (record.getObjVal? "person").toOption with
    | some declared => declared.getNat?
    | none => if adults.size == 1 then pure 0 else throw "identify the adult recipient"
  let some adult := adults[person]? | throw "identify the adult recipient"
  let agrees (field : String) (expected : Json) :=
    let declared := (adult.getObjVal? field).toOption
    declared.isNone || declared == some expected
  if !(["resident", "taxResident"].all (agrees · (.bool true))) ||
      !(["residence", "residenceCountry"].all (agrees · (.str "MV"))) then
    throw "only the resident individual calculation is computed"
  return person

def checkAnnualReceiptDate (year : Nat) (record : Json) : Except String Unit := do
  if (record.getObjVal? "date").isOk then
    let some date := dateKey? (strField record "date") | throw "give a valid payment date within the tax year"
    let month := date / 100 % 100
    let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
    let days := if month == 2 then (if leap then 29 else 28)
      else if [4, 6, 9, 11].contains month then 30 else 31
    if date / 10000 != year || date % 100 > days then throw "give a valid payment date within the tax year"

end MvGlobal
