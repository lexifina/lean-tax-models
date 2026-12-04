namespace UsGlobal.StatesKeys.NY

-- N.Y. Tax Law §§ 860(h)(2)-(3), 861, 862: route flat NY electing S-corp PTET company inputs
-- (`allShareholdersNyResidents`, `nySourceSharePct`) to `NyPit.companyCharges` alongside `nyPtet`.
def companyKeys : List String := ["nyBrownfield", "nyMctmt", "nyPtet", "ny9A", "allShareholdersNyResidents", "nySourceSharePct"]
def householdKeys : List String := []

end UsGlobal.StatesKeys.NY
