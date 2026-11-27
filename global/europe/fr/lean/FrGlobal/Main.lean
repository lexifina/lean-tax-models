import FrGlobal.ParticipationExpense
import FrGlobal.Model
import FrGlobal.CxxConcepts
import FrGlobal.Y2026.Model
import FrGlobal.Cover
import FrGlobal.HouseholdConcepts
import FrGlobal.CxeConcepts
import FrGlobal.MF
import FrGlobal.IncomeCharacterConcepts
import FrGlobal.ParticipationLoss
-- statutory corrections (cover/MF6): FrGlobal.MF.dated wraps FrGlobal.Cover.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain (fun a => legacyMain ("fr" :: a)) FrGlobal.model args
/-- `frglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.10 dated model (2025, 2026). -/
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain (fun a => legacyMain ("fr" :: a)) (FrGlobal.ParticipationExpense.dated (FrGlobal.ParticipationLoss.dated (FrGlobal.IncomeCharacterConcepts.dated (FrGlobal.HouseholdConcepts.dated (FrGlobal.CxxConcepts.wrap (FrGlobal.CxeConcepts.wrapD FrGlobal.MF.dated)))))) args
