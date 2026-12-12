import CnGlobal.NeeqShareOrigin
import CnGlobal.ForeignBranchShareLoss
import CnGlobal.OffshoreTrustResidence
import CnGlobal.RestrictedShareIncome
import CnGlobal.Model
import CnGlobal.Y2026.Model
import CnGlobal.Cover
import CnGlobal.CxeConcepts
import CnGlobal.HouseholdConcepts
import CnGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead
-- statutory corrections (cover/MF6): CnGlobal.MF.dated wraps CnGlobal.Cover.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CnGlobal.model args
-- optional statutory inputs: CnGlobal.Cover.dated (CnGlobal.dated plus rules read only from keys absent by default)
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 grade C: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

/-- Qualification, capital-income and municipal property input diagnostics on both rule years. -/
def inputDiagnostics (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if CnGlobal.Qualification.hasHigh g then CnGlobal.Qualification.diagnostic "high-technology qualification" (CnGlobal.Qualification.high g) else []) ++
      (if CnGlobal.Qualification.hasSmall g then CnGlobal.Qualification.diagnostic "business qualification" (CnGlobal.Qualification.small g (CnGlobal.Corporate.base.taxableProfit g.company)) else []) ++
      CnGlobal.Corporate.smallInputWarnings g ++
      CnGlobal.Corporate.labourPaymentWarnings g ++
      CnTax.payrollPeriodWarnings g.household ++
      CnTax.fundAssessmentWarnings g.household ++
      CnTax.socialAssessmentWarnings g.household ++
      (if g.entity != .company then CnTax.capitalGainsScopeWarnings g.household else []) ++
      CnTax.otherComprehensiveWarnings g.household ++
      CnTax.personalPensionWarnings g.household ++
      CnTax.netBusinessDonationWarnings g.household ++
      CnGlobal.Capital.nonInstitutionalInterestNotes CnGlobal.Capital.companyInterest g ++
      CnGlobal.Capital.individualInterestWarnings g ++
      CnGlobal.Capital.institutionalLoanWarnings g ++
      CnGlobal.Capital.nationalBondWarnings g ++
      CnGlobal.Capital.lotteryWarnings g ++
      CnGlobal.Capital.personalPensionDistributionWarnings g ++
      CnGlobal.Capital.listedDividendWarnings g ++
      CnGlobal.Capital.housingRentWarnings g ++
      (if g.year == 2026 then CnGlobal.Capital.homeSaleWarnings g else []) ++
      (if g.year == 2026 then CnGlobal.Property.cityPilotInputWarnings g else []) ++
      (if g.year == 2026 then CnGlobal.Property.propertyPlaceWarnings g else []) ++
      (if g.year == 2026 then CnGlobal.Property.companyHomePropertyWarnings g else []) ++
      (if g.year == 2026 then CnGlobal.Property.ordinaryPropertyWarnings g else []) ++
      (if g.year == 2026 then CnGlobal.Property.personalHomeRentalWarnings g else []) ++
      (if g.year == 2026 then CnGlobal.Property.homeDeedAreaWarnings g else []) ++
      (if g.year == 2026 then CnGlobal.Consumption.smallInputWarnings g else []) ++
      (if g.year == 2026 then CnGlobal.Consumption.generalCreditWarnings g else []) }

def qualificationDated (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := inputDiagnostics d.base, years := d.years.map inputDiagnostics }

namespace CnGlobal.Resources
open TaxKernel TaxKernel.Global Lean

/-- Beijing decree183 art12 / IIT art6(1): pass the explicitly supplied municipal
scope to the household pension calculation, including the bonus alternative.
Only an absent nested region inherits root CN-BJ for a parsed household,
including the parser's default household entity. Companies remain excluded.
Source/conditions: owners/CN/DEFAULT_HOUSEHOLD_LOCALITY_REVIEW.md; both2025/2026. -/
def municipalityInput (input : String) : String :=
  match Json.parse input with
  | .error _ => input
  | .ok j =>
    if TaxKernel.K.«entity».str j == "company" || TaxKernel.K.«region».str j != "CN-BJ" then input else
    match j.getObjVal? TaxKernel.K.«household».name with
    | .ok (.obj fields) =>
      let h := Json.obj fields
      match h.getObjVal? TaxKernel.K.«region».name with
      | .ok _ => input
      | .error _ => Json.compress (j.setObjVal! TaxKernel.K.«household».name (h.setObjVal! TaxKernel.K.«region».name (toJson ("CN-BJ" : String))))
    | _ => input

/-- Country-specific additional gross receipts belong in both resource totals.
Tax computation is unchanged; retain the generic parser/year/date guards. -/
def line (input output : String) : String :=
  match Json.parse input, Json.parse output with
  | .ok j, .ok o =>
    match parseGlobal j with
    | .ok g =>
      if g.entity != .household then output else
      let extra := (TaxKernel.K.«adults».arr g.household.raw).toList.foldl (fun s a =>
        s + CnTax.otherComprehensiveKeys.foldl (fun n k => n + pos (intField a k)) 0) 0
      if extra <= 0 then output else
      match (o.getObjValD TaxKernel.K.«gross».name).getInt?, (o.getObjValD TaxKernel.K.«net».name).getInt? with
      | .ok gross, .ok net => Json.compress ((o.setObjVal! TaxKernel.K.«gross».name (toJson (gross + extra))).setObjVal! TaxKernel.K.«net».name (toJson (net + extra)))
      | _, _ => output
    | .error _ => output
  | _, _ => output

partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let input ← h.getLine
  if input.isEmpty then return
  let t := municipalityInput input.trimAscii.toString
  if !t.isEmpty then
    o.putStrLn (TaxKernel.Global.withUnknownInputs t (line t (guardLine lawDate (yearsLine dm.base dm.forYear args lawDate) (TaxKernel.Global.aliasLine t))))
  loop dm args lawDate h o

def run (dm : DatedModel) (args : List String) : IO UInt32 := do
  if !args.contains "--global" || args.contains "--version" || args.contains "--years" then
    return ← datedMain legacyMain dm args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  let o ← IO.getStdout
  loop dm rest lawDate (← IO.getStdin) o
  o.flush
  return 0

end CnGlobal.Resources

def main (args : List String) : IO UInt32 :=
  CnGlobal.Resources.run (CnGlobal.NeeqShareOrigin.dated args (CnGlobal.ForeignBranchShareLoss.dated (CnGlobal.OffshoreTrustResidence.dated (CnGlobal.RestrictedShareIncome.dated (qualificationDated (datedBusinessDisposalCoverage (CnGlobal.HouseholdConcepts.dated (CnGlobal.CxeConcepts.wrapD CnGlobal.MF.dated)))))))) args
