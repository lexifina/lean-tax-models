import GdGlobal.Model
import GdGlobal.Y2026.Capital
import GdGlobal.Y2026.PitLine
import GdGlobal.Y2026.Social
import TaxKernel.Global2

/-!
# GD: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| VAT | unknown (builder_query: electricity) | |
| PIT, others | unknown | |
-/

namespace GdGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax (companies)" =>
    .same "Standing corporate rate28%: ITA Cap149 FifthSchedule/SRO25of2018 s1/3 effective1January2019. Withholding15% on listedThirdSchedulepayments, dividendsnotlisted; Act27of2015 s11/18. Later2026amending-indexcoverage not certified."
  | "2200 National Insurance employer" =>
    .replace GdGlobal.Y2026.Social.families
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace [GdGlobal.Y2026.capF26]
  | "4400 Property transfer tax (F2)" => .same "Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: property transfer tax paid by the seller, 5 % on a transfer to a resident and 15 % to a non-resident, on values above XCD 20,000 (XCD 150,000 for a transfer by deed); non-resident purchasers also need an alien landholding licence at 10 % of the value."
  | "Value Added Tax" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := [{ oecd := .estate, why := "Complete list of 2026 fiscal measures: Budget Statement 2026 (1.12.2025) announces no new tax and no rate change; it keeps the cost-of-living package (petrol and diesel taxes reduced to ..." }, { oecd := .wealth, why := "Complete list of 2026 fiscal measures: Budget Statement 2026 (1.12.2025) announces no new tax and no rate change; it keeps the cost-of-living package (petrol and diesel taxes reduced to ..." }],
    notes := ["GD 2026: kernel 2.10.0 dated model; family statuses in GdGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => GdGlobal.F2Property16.notes26 g ++ [] ++ (GdGlobal.Y2026.Social.notes26 g) }

def model : GlobalModel := GdGlobal.model.forYear plan

#guard (GdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GdGlobal.Y2026

namespace GdGlobal
open TaxKernel TaxKernel.Global

/-- GD with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end GdGlobal
