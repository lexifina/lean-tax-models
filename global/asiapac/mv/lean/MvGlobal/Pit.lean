import MvTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MvGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model, unchanged (`ofCountry`). -/
def base : GlobalModel := GlobalModel.ofCountry MvTax.country

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

def annualReceiptOwner (g : CanonGlobal) (record : Json) : Except String Nat := do
  let adults := TaxKernel.K.«adults».arr g.household.raw
  let person ← match (record.getObjVal? TaxKernel.K.«person».name).toOption with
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
  if (record.getObjVal? TaxKernel.K.«date».name).isOk then
    let some date := dateKey? (TaxKernel.K.«date».str record) | throw "give a valid payment date within the tax year"
    let month := date / 100 % 100
    let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
    let days := if month == 2 then (if leap then 29 else 28)
      else if [4, 6, 9, 11].contains month then 30 else 31
    if date / 10000 != year || date % 100 > days then throw "give a valid payment date within the tax year"

private def rd (d : String) : Bool := (checkAnnualReceiptDate 2026 (Lean.Json.mkObj [("date", d)])).toBool
private def rd28 (d : String) : Bool := (checkAnnualReceiptDate 2028 (Lean.Json.mkObj [("date", d)])).toBool
private def rd00 (y : Nat) (d : String) : Bool := (checkAnnualReceiptDate y (Lean.Json.mkObj [("date", d)])).toBool
-- provenance: property (Gregorian calendar; the receipt date must fall in the tax year: 2026 not leap, 2028 leap, 2100 not leap, 2000 leap; 30-day months April, June, September, November)
#guard rd "2026-02-28" && !rd "2026-02-29" && rd28 "2028-02-29" && !rd00 2100 "2100-02-29" && rd00 2000 "2000-02-29"
#guard !rd "2026-04-31" && rd "2026-04-30" && !rd "2026-06-31" && !rd "2026-09-31" && !rd "2026-11-31"
#guard rd "2026-12-31" && rd "2026-01-31" && rd "2026-10-31" && !rd "2025-12-31" && !rd "2027-01-01"

end MvGlobal
