import JoGlobal.Model
import JoGlobal.Y2026.Model
import JoGlobal.HouseholdConcepts
import JoGlobal.MF
import JoGlobal.Residence
import JoGlobal.CxeConcepts
import JoGlobal.DividendRecipient
-- statutory corrections (cover/MF6): JoGlobal.MF.dated wraps JoGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain JoGlobal.model args
-- residence (G-gfr2c-JO, 2026-11-30): JoGlobal.Residence.dated is the outermost layer (non-resident natural person, Income Tax Law 34/2014 arts. 9, 11, 12)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (JoGlobal.Residence.dated (JoGlobal.HouseholdConcepts.dated (JoGlobal.DividendRecipient.wrapD JoGlobal.MF.dated))) args
