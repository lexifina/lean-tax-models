import McGlobal.Pit

/-!
# MC 2025: Social family not reached (incomplete)

* 2200 Employer social contributions and payroll taxes (Caisses sociales de Monaco (CAR 60 % employeur, CCSS employeur 13,15 % in the 1.x model's CSM captures; ceilings not read)): tried not read (no dated employer rates with quotes in the 1.x model or fetched texts); would unlock: the act's 2025 employer rates and ceilings (official consolidation or the 1.x model's parameters with quotes)
-/

namespace McGlobal.Social
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (g.entity == .company && g.company.payroll > 0) || g.household.adults.any (fun a => 0 < a.wages) then ["2200 Employer social contributions and payroll taxes: not modelled (incomplete: not read (no dated employer rates with quotes in the 1.x model or fetched texts))"] else [])
  ++ (if g.entity == .household && (arrField g.household.raw "adults").any (fun adult => match adult.getObjVal? "selfEmployment" with | .ok (.num amount) => amount.mantissa != 0 | _ => false) then ["2300 Independent-worker contributions not computed (incomplete): net earnings do not establish local affiliation, insured months or the applicable pension class."] else [])


end McGlobal.Social
