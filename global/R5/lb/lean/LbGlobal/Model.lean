import LbTax.Legacy
import TaxKernel.Global
import LbGlobal.Consumption
import LbGlobal.Sub
import LbGlobal.Corporate
import LbGlobal.Social
import LbGlobal.Payroll
import LbGlobal.Transfers
import LbGlobal.Other
import LbGlobal.Property
import LbGlobal.CapitalIncome
import LbGlobal.Vehicles
import LbGlobal.Records

/-! # Lebanon: kernel-2.0 model (consumption/excise, corporate, social employee & employer, transfers, property, Title III capital income, vehicles, stamp & betting duties) -/

namespace LbGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionUnsupported g ++ corporateUnsupported g ++ socialUnsupported g ++ payrollUnsupported g
    ++ transfersUnsupported g ++ builtPropertyUnsupported g ++ vehiclesUnsupported g ++ recordsUnsupported g

def model : GlobalModel :=
  { (GlobalModel.ofCountry LbTax.country) with
    inputNotes := LbGlobal.subNotes,  -- L057 (reviewer D20): sub-categories outside LbSub, reported
    families := [consumption, corporate, socialEmployee, social, transfers, capitalIncome, builtProperty, vehiclesFamily, recordsFamily],
    unsupported := unsupported,
    absent := otherAbsent,
    notes := ["Lebanon 2025, kernel 2.0 (global/R5/lb); primary statutes cited per charge"] }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : HouseholdLine) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (LbTax.country.computeWith args c).toJson :=
  conservative_pit model LbTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end LbGlobal
