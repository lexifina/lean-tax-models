import UsGlobal.StatesKeys.AZ
import UsGlobal.StatesKeys.CA
import UsGlobal.StatesKeys.FL
import UsGlobal.StatesKeys.GU
import UsGlobal.StatesKeys.IL
import UsGlobal.StatesKeys.NC
import UsGlobal.StatesKeys.NY
import UsGlobal.StatesKeys.TX
import UsGlobal.StatesKeys.VA
import UsGlobal.StatesKeys.VT
import UsGlobal.StatesKeys.WA
import UsGlobal.StatesKeys.Fed

namespace UsGlobal.StatesKeys

def companyKeys : List String :=
  AZ.companyKeys ++ CA.companyKeys ++ FL.companyKeys ++ GU.companyKeys ++ IL.companyKeys ++ NC.companyKeys ++ NY.companyKeys ++ TX.companyKeys ++ VA.companyKeys ++ VT.companyKeys ++ WA.companyKeys ++ Fed.companyKeys

def householdKeys : List String :=
  AZ.householdKeys ++ CA.householdKeys ++ FL.householdKeys ++ GU.householdKeys ++ IL.householdKeys ++ NC.householdKeys ++ NY.householdKeys ++ TX.householdKeys ++ VA.householdKeys ++ VT.householdKeys ++ WA.householdKeys ++ Fed.householdKeys

end UsGlobal.StatesKeys
