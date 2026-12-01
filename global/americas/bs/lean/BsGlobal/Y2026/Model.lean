import BsGlobal.Model
import BsGlobal.Y2026.Social
import BsGlobal.Y2026.Consumption
import TaxKernel.Global2

/-!
# BS: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| all | unknown (C; 4100 and 6000 changes B in research: builder_query) | |
-/

namespace BsGlobal.Y2026
open TaxKernel TaxKernel.Global


open AmerCommon in
/-- BS 0: the 2025 withStack family rebuilt on the 2026 PIT (PATTERN 2): charge = the 2026 income tax with the stacked income less without it. -/
def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((k26.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: no personal income tax in the Bahamas: the 2026 budget introduces none; the stacked tax follows the 2026 PIT line"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Value Added Tax" =>
    .replace BsGlobal.Y2026.Consumption.families
  | "Withholding on payments abroad (none levied)" =>
    .same "Complete list of 2026 measures: Budget Communication FY2026/27 \"Key Revenue Measures\" and its revenue review: VAT removed from unprepared and uncooked grocery food from 1.4.2026 (VAT Act amended); FY2026/27: zero-rating for first-time homeowners extended to multi-unit buildings; duty cuts (chair lifts 45 % to 0, wigs and human hair, household plastics, paper goods, sanitary products) an (B; resolved by hand: the Budget Communication FY2026/27 list of measures names no income tax, payroll tax, excise, stamp duty or inheritance measure)"
  | "2200 National Insurance employer" =>
    .replace [BsGlobal.Y2026.sscF26]
  | "2300 Self-employed National Insurance (G3)" => .replace [BsGlobal.G3Wages6.family26]
  | "1100 capital income and gains stacked on the 1.x model" => .replace [capF26]
  | "5200 Business licence tax" =>
    .same "Business Licence Act, 2023 Second Schedule Part I unchanged for 2026; the Business Licence (Amendment) Act, 2025 adds a credit for DMTT payers only (PwC The Bahamas, reviewed 21 July 2026) (tab corprate)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (BsGlobal.Y2026.k26.computeWith args c).toJson) BsGlobal.Y2026.pitEvidence26,
    families := familyYear,
    absent := [{ oecd := .estate, why := "Complete list of 2026 measures: Budget Communication FY2026/27 \"Key Revenue Measures\" and its revenue review: VAT removed from unprepared and uncooked grocery food from 1.4.2026 (VAT Act amended); FY2026/27: zero-rating for first-time homeowners extended to multi-unit buildings; duty cuts (B; resolved by hand: the Budget Communication FY2026/27 list of measures names no income tax, payroll tax, excise, stamp duty or inheritance measure)" }, { oecd := .wealth, why := "Complete list of 2026 measures: Budget Communication FY2026/27 \"Key Revenue Measures\" and its revenue review: VAT removed from unprepared and uncooked grocery food from 1.4.2026 (VAT Act amended); FY2026/27: zero-rating for first-time homeowners extended to multi-unit buildings; duty cuts (B; resolved by hand: the Budget Communication FY2026/27 list of measures names no income tax, payroll tax, excise, stamp duty or inheritance measure)" }],
    notes := ["BS 2026: kernel 2.10.0 dated model; family statuses in BsGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => BsGlobal.G3Wages6.notes26 g ++ [] ++ (BsGlobal.Y2026.Consumption.unsupported26 g) ++ (BsGlobal.Y2026.notes26 g ++ BsGlobal.Corporate.unsupported args g ++ BsGlobal.Capital.unsupported args g ++ BsGlobal.Transfers.unsupported args g) }

def model : GlobalModel := BsGlobal.model.forYear plan

#guard (BsGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard ((BsGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [capF26.name]
#guard model.year == "2026"

end BsGlobal.Y2026

namespace BsGlobal
open TaxKernel TaxKernel.Global

/-- BS with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end BsGlobal
