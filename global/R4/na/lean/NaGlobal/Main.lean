import NaGlobal.Model
import NaGlobal.ConsumptionTaxConcepts
import NaGlobal.SupplyTaxConcepts
import NaGlobal.Y2026.Model
import NaGlobal.Periods
import NaGlobal.HouseholdConcepts
import NaGlobal.MF
import NaGlobal.CxeConcepts
-- statutory corrections (cover/MF6): NaGlobal.MF.dated wraps NaGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain NaGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.headingMain legacyMain (NaGlobal.SupplyTaxConcepts.dated (NaGlobal.ConsumptionTaxConcepts.dated 500000 true (NaGlobal.HouseholdConcepts.dated (NaGlobal.CxeConcepts.wrapD NaGlobal.MF.dated)))) NaGlobal.periods NaGlobal.headings args
