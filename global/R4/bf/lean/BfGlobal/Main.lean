import BfGlobal.Model
import BfGlobal.Y2026.Model
import BfGlobal.Rental
import BfGlobal.CorporateBase
import BfGlobal.FamilyCredit

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BfGlobal.model args
def main (args : List String) : IO UInt32 :=
  let dm := BfGlobal.dated
  let corrected := { dm with
    base := BfGlobal.withCertifiedChildrenCreditYears (BfGlobal.withCorporateBase (BfGlobal.withRentalExemption dm.base))
    years := dm.years.map fun y => BfGlobal.withCertifiedChildrenCreditYears (BfGlobal.withCorporateBase (BfGlobal.withRentalExemption y)) }
  TaxKernel.Global.datedMain legacyMain corrected args
