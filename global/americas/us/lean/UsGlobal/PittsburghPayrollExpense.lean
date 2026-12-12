import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# City of Pittsburgh payroll expense tax, 2026 (53 P.S. § 6924.303; Pittsburgh Code Title Two, Art. IX)


Official text read: City of Pittsburgh Department of Finance, "Taxes" page, Payroll Expense Tax section (pittsburghpa.gov/
City-Government/Finance-Budget/Taxes, "last updated: 03/05/2026", read 4 Dec 2026 in the laptop browser): "Tax Rate 5½
Mills (.0055) or .55%"; "All persons who engage, hire, employ, or contract with one or more individuals, as employees,
to perform work or render services within the City of Pittsburgh. The Payroll Tax is computed on the employer's total
payroll expense (total compensation) associated with business activity in the City. ... You do not need to be located
in the City of Pittsburgh to be subject to this tax."; "The Payroll Tax is fifty-five hundredths of a percent (.55% or
.0055) of payroll expense generated as a result of an employer conducting business within the City of Pittsburgh";
"No discounts are available for the Payroll Tax."; "A charitable organization, shall calculate the tax that would
otherwise be attributable to the City of Pittsburgh and file a return, but shall only pay the tax on that portion of
its payroll expense attributable to business activi[ty]" (unrelated business). The employer bears it; it is not
withheld from wages.

Input (company, household or top level): `pittsburghPayroll` (payroll expense attributable to work in the City in
2026); a charitable organization (`charitableOrganization` true) is taxed only on `pittsburghBusinessActivityPayroll`.
-/
namespace UsGlobal.PittsburghPayrollExpense
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def holder (g : CanonGlobal) : Option Json :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«pittsburghPayroll».has c then some c
  else if TaxKernel.K.«pittsburghPayroll».has g.household.raw then some g.household.raw
  else if TaxKernel.K.«pittsburghPayroll».has g.raw then some g.raw
  else none

def charges (g : CanonGlobal) : List Charge :=
  match holder g with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let charitable := TaxKernel.K.«charitableOrganization».bool o false
    let base := if charitable then pos (TaxKernel.K.«pittsburghBusinessActivityPayroll».int o) else pos (TaxKernel.K.«pittsburghPayroll».int o)
    if base == 0 then [] else
    [charge .sscEmployer "Pittsburgh payroll expense tax" base id (fun x => divR .halfUp (x * 55) 10000) (level := .local)
      (bearer := .employer)
      (statute := s!"53 P.S. § 6924.303; City of Pittsburgh Payroll Expense Tax: .55 % (5½ mills) of payroll expense for work in the City {base}{if charitable then " (charitable organization: business-activity payroll only)" else ""}; 2026")]

def family : Family :=
  { name := "1344 Pittsburgh payroll expense tax 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.PittsburghPayrollExpense
