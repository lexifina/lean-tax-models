import WsGlobal.WageRecords

/-!
# Samoa 2025: provident fund contributions are non-tax (2200)

National Provident Fund Act 1972 (employer 10 %) credits members' individual accounts: a compulsory saving, non-tax under OECD Revenue Statistics (as CPF). No other employer social security contribution or payroll tax found (registry).
-/

namespace WsGlobal.Social
open TaxKernel TaxKernel.Global

def families : List Family := [WageRecords.family]

def absent : List Absent :=
  [{ oecd := .sscEmployer, why := "National Provident Fund Act 1972 (employer 10 %): provident fund credited to members' accounts, non-tax (OECD)" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := WageRecords.unsupported g

#guard absent.length == 1

end WsGlobal.Social
