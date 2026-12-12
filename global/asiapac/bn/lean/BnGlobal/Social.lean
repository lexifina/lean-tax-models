import BnGlobal.Pit

/-!
# Brunei 2025: provident fund contributions are non-tax (2200)

National Retirement Scheme Act Cap. 273 (SPK) (employer 8.5 %) credits members' individual accounts: a compulsory saving, non-tax under OECD Revenue Statistics (as CPF). No other employer social security contribution or payroll tax found (registry). Grade B.
-/

namespace BnGlobal.Social
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .sscEmployer, why := "National Retirement Scheme Act Cap. 273 s. 10(1) and Schedule 2: employer contributions to members' accounts are classified as non-tax (OECD); contributions are not computed" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .household && g.household.adults.any (fun a => a.wages > 0) then
    ["National Retirement Scheme: employee eligibility conditions are not fully checked",
     "National Retirement Scheme: employer contributions, where applicable, are not computed"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 1

end BnGlobal.Social
