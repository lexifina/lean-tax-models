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
/-- CGI art. 200 A, income 2024: expose the existing year-aware legacy PIT.
Held official text:, version 2020-12-31,
SHA256 c227d7c05dc46bf01b2bb614429c3769a1ebb4c68c497bee17324ec4eff4e7f4.
No annual parameter is copied from 2025. Additional global families remain
unassessed for 2024; the 2025 and 2026 correction layers are not applied here. -/
def frLegacy2024 : TaxKernel.Global.GlobalModel :=
  let legacy := FrGlobal.model.forYear {
    year := 2024
    pit := .same "CGI art. 200 A, income 2024; existing legacy PIT reads the input year and selects FrTax.p2024; held official version 2020-12-31"
    keepUnsupported := false
    notes := ["2024: existing legacy household income-tax calculation only; additional global tax families are unassessed for this year."] }
  { legacy with
    -- CGI arts. 200 A, 1 A and 28: income records enter the same statutory household bases.
    route := fun g => FrGlobal.MF.foldRecords [.interest, .dividend, .rent] g g.household
    -- CGI art. 200 A dates ordinary income tax; other native charges retain their markers.
    -- The named capital-income allocation remains unchanged.
    pitCharges := fun j => (FrGlobal.pitCharges j).map fun c =>
      if c.tax == "incomeTax" then c.citeYear 2024 "CGI art. 200 A; existing year-aware legacy PIT"
      else c }

/-- `frglobal`: native legacy mode; dated global mode for 2024, 2025 and 2026. -/
def main (args : List String) : IO UInt32 :=
  let dated := FrGlobal.ParticipationExpense.dated (FrGlobal.ParticipationLoss.dated (FrGlobal.IncomeCharacterConcepts.dated (FrGlobal.HouseholdConcepts.dated (FrGlobal.CxxConcepts.wrap (FrGlobal.CxeConcepts.wrapD FrGlobal.MF.dated)))))
  TaxKernel.Global.datedMain (fun a => legacyMain ("fr" :: a))
    { dated with years := frLegacy2024 :: dated.years } args
