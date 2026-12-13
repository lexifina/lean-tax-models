import SgTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SgGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model, unchanged (`ofCountry`). -/
def base : GlobalModel :=
  let m := GlobalModel.ofCountry SgTax.country
  { m with
    pitCharges := fun j =>
      let d := j.getObjValD TaxKernel.K.«detail».name
      let statute := match d.getObjVal? TaxKernel.K.«cpfEmployerStatute».name with
        | .ok (.str value) => value
        | _ => "CPF Act 1953 First Schedule; CPF Board year-specific Table 1"
      let employeeStatute := match d.getObjVal? TaxKernel.K.«cpfEmployeeStatute».name with
        | .ok (.str value) => value
        | _ => "CPF Act 1953 First Schedule; CPF Board year-specific Table 1"
      -- Cite the employee rule as well as the employer rule, including published Nil.
      (legacyCharges j).map (fun ch => if ch.oecd == .sscEmployee then
        { ch with statute := employeeStatute } else ch) ++ [flatCharge .sscEmployer "CPF employer contribution"
        (TaxKernel.K.«cpfEmployerContribution».int d) (level := .social) (bearer := .employer)
        (statute := statute)] }

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end SgGlobal
