import GdGlobal.Model
import GdGlobal.Y2026.Capital
import GdGlobal.Y2026.PitLine
import GdGlobal.Y2026.Social
import TaxKernel.Global2

/-!
# GD: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: The generated budget-only absent labels for
OECD 4200/4300 were withdrawn: the official Ministry of Finance 2026 Budget
Statement (presented 1 December 2025, https://www.finance.gd/docs/2025/Budget_Speech_2026.pdf,
SHA-256
629f98d5a27696948e7b8a4b4c54e64095e5349042f3894d33f4b01d82f48055)
describes selected reliefs but is not an exhaustive revenue-law index. No
operative 2026 provision establishing absence has been read.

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
  | "1100 capital and other receipts (uncomputed)" =>
    .replace [GdGlobal.Y2026.capF26]
  | "4400 Property transfer tax (F2)" => .same "Cap. 257C ss. 2, 4-6 as amended by Act 23/2015: property-transfer charge requires citizenship, property class, market value, transfer kind, connectedness and exemption facts; generic property transfer input is uncomputed on this key"
  | "Value Added Tax" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := GdGlobal.Property.absent,
    notes := ["GD 2026: kernel 2.10.0 dated model; family statuses in GdGlobal/Y2026/Model.lean", "GD 2026: OECD 4200 net-wealth and 4300 estate/gift tax status has not been established from the held law; treatment not computed"],
    keepUnsupported := false,
    unsupported := fun args g => GdGlobal.F2Property16.notes26 g ++ GdGlobal.Property.unsupported args g ++ (GdGlobal.Y2026.Social.notes26 g) ++ GdGlobal.Capital.unsupported args g ++ GdGlobal.Corporate.swissRoyaltyStatus g ++ GdGlobal.Corporate.swissBusinessProfitStatus g }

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
