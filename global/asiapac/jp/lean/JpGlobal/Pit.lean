import JpTax.Legacy
import TaxKernel.Global
import JpGlobal.R7Social
import JpGlobal.Retirement
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Japan: kernel-2.0 model around the pre-kernel 1.x model (`cmp/jp`), wrapped by its own line function. -/

namespace JpGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x exe's line (`runLine` without the final `compress`). -/
def pitLine (args : List String) (j : Json) : Json :=
  let h := { _root_.parseHousehold j with oecd := args.contains "--oecd", ordinaryEmployeeEstimate := false, socialPaid := (TaxKernel.K.«jpNationalPensionPaidAmounts».arr j).toList.map (fun x => (fromJson? x : Except String Int).toOption.getD 0) }
  let h := { h with retirementForBasic := if h.year == 2025 && !h.oecd then Cover.pensionRetirementForBasic j else 0 }
  let r := JpTax.compute h
  let r := if R7Social.enabled j then
    { r with employeeSocial := r.persons.foldl (fun acc (_, _, s) => acc + s.koyo) 0 } else r
  resultJson h r

def base : GlobalModel := GlobalModel.ofLine "JP" "Japan" "JPY" 2025 pitLine

/-- The 1.x income tax of a household (for stacking). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (pitLine args c.raw)

end JpGlobal
