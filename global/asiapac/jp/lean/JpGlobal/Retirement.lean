import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace JpGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def retireDeduction (y : Int) : Int :=
  let y := max 1 y
  max 800000 (if y ≤ 20 then 400000 * y else 8000000 + 700000 * (y - 20))

def retireIncome (a : Json) : Int :=
  let amt := pos (TaxKernel.K.«retirementAllowance».int a)
  let y := TaxKernel.K.«serviceYears».int a 1
  let x := pos (amt - retireDeduction y)
  if y ≤ 5 then (if TaxKernel.K.«officer».bool a then x else min x 3000000 / 2 + pos (x - 3000000)) else x / 2

private def ordinaryRecord (record : Json) (fields zeroFields : List String) : Bool :=
  match record with
  | .obj obj => obj.toList.all fun (key, value) => fields.contains key ||
      (zeroFields.contains key && value == toJson (0 : Int)) ||
      (key == "children" && value == Json.arr #[]) ||
      (key == "married" && value == Json.bool false) ||
      (key == "resident" && value == Json.bool true) ||
      (key == "kind" && value == toJson "household") ||
      (key == "schema" && value == toJson "global/2.0") ||
      (key == "jpSG1AnnualDeclaredShareRouteVerified" && value == Json.null) ||
      (["country", "residence"].contains key && value == toJson "JP")
  | _ => false

def pensionRetirementForBasic (household : Json) : Int := Id.run do
  -- 所得税法2(1)(30),30,35,86,87; 措置法41の16の2: one resident's annual receipts, not payment withholding.
  let [adult] := (TaxKernel.K.«adults».arr household).toList | return 0
  unless ordinaryRecord household ["adults", "id", "entity", "year", "jpRetirementSettlement"]
      ["interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"] &&
      TaxKernel.K.«jpRetirementSettlement».str household "final" == "final" &&
      ordinaryRecord adult ["age", "pension", "retirementAllowance", "terminationPayment", "retirementLumpSum", "serviceYears", "officer"]
        ["wages", "selfEmployment"] && TaxKernel.K.«pension».int adult > 0 &&
      ((adult.getObjValAs? Nat "serviceYears").toOption.any (· > 0)) &&
      ((adult.getObjVal? TaxKernel.K.«officer».name).toOption.isNone || (adult.getObjValAs? Bool "officer").toOption == some false) do return 0
  let payments := ["retirementAllowance", "terminationPayment", "retirementLumpSum"].filterMap fun key =>
    (adult.getObjValAs? Nat key).toOption.filter (· > 0)
  let [payment] := payments.eraseDups | return 0
  let income := retireIncome (adult.setObjVal! TaxKernel.K.«retirementAllowance».name (toJson payment))
  -- 所得税法35(4): leave higher non-pension income to the separate public-pension deduction schedule.
  return if income ≤ 10000000 then income else 0

end JpGlobal.Cover
