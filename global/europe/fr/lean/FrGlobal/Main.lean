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
open TaxKernel TaxKernel.Global Lean

/-- CGI arts. 150-0 A I1 and 200 A 1 A2/B1: ordinary listed-share gains
enter the existing 2024 household income tax. The increment preserves the
shared collection threshold and existing household tax calculation.
Held sources: (2024-07-01)
(2020-12-31); full hashes and conditions in the owner's source log.
Nominal price/cost inputs supply the adjusted statutory acquisition basis;
special accounts, business holdings and prior carried losses are outside this
assessment. Additional disposal social levies and surtaxes remain unassessed. -/
def frListedDisposals2024 : Family :=
  { name := "1100 ordinary listed-share disposal income tax (2024)"
    covers := [.pit]
    run := fun args g _ =>
      if g.year != 2024 || g.entity != .household ||
          !(g.household.adults.length == 1 || g.household.married) ||
          !(g.household.adults.all (fun a => a.selfEmployment == 0)) ||
          boolField g.household.raw "frCapitalScaleOption" ||
          boolField g.household.raw "frTaxFavouredSecuritiesAccount" ||
          intField g.household.raw "frCapitalLossCarryForward" != 0 then [] else
      let ds := g.disposals.filter (fun d => d.kind == .listedShares && d.listed)
      if ds.isEmpty then [] else
      let c := FrGlobal.MF.foldRecords [.interest, .dividend, .rent] g g.household
      let gain := isum (ds.map (·.gain))
      let withGain := c.raw.setObjVal! "capitalGains" (toJson (c.capitalGains + gain))
      let before := FrGlobal.pitLine args c.raw
      let after := FrGlobal.pitLine args withGain
      [flatCharge .pit "Income tax arising on ordinary listed-share disposals"
        (jInt after "incomeTax" - jInt before "incomeTax")
        (event := "disposals")
        (statute := "CGI arts. 150-0 A I1 and 200 A 1 A2/B1; income 2024; incremental existing household income tax only; other disposal levies unassessed")] }

def frLegacy2024 : TaxKernel.Global.GlobalModel :=
  let legacy := FrGlobal.model.forYear {
    year := 2024
    pit := .same "CGI art. 200 A, income 2024; existing legacy PIT reads the input year and selects FrTax.p2024; held official version 2020-12-31"
    extra := [frListedDisposals2024]
    keepUnsupported := false
    unsupported := fun _ g => if g.disposals.isEmpty then [] else
      ["2024 disposal assessment covers only ordinary listed shares of a household without a scale election, special account or prior carried losses; social levies and additional surtaxes on these records are not assessed. Other disposal classes remain unassessed."]
    notes := ["2024: existing native household PIT plus ordinary listed-share disposal income tax; additional disposal social levies/surtaxes and other global tax families are unassessed."] }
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
