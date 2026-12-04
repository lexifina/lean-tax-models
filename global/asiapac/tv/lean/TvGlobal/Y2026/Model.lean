import TaxKernel.Global2
import TvGlobal.Model

/-!
# TV: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)


Updated (fixq_gs71, TV-02): added 2026 employer National Provident Fund contribution (`TvGlobal.Social.family26`, 10 % under Provident Fund Act Cap. 32.08 s. 12 and Contributions Regulations Cap. 32.08.4 Schedule 1 para 2) and removed `.sscEmployer` from 2026 `absent`.

| 2025 family | 2026 |
|---|---|

-/

namespace TvGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax on resident companies (30 %) (G2)" => .replace [TvGlobal.G2Company2.family26]
  | "1200 Non-resident withholding (Schedule 5) (G2)" => .replace [TvGlobal.G2Company3.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Income Tax Act rates and the National Provident Fund rate not amended.",
    families := familyYear,
    extra := [TvGlobal.Social.family26],
    absent := [{ oecd := .payroll, why := "List screen (on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year)." },
               { oecd := .propertyRecurrent, why := "List screen (on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year)." },
               { oecd := .wealth, why := "List screen (on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year)." },
               { oecd := .estate, why := "List screen (on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year)." },
               { oecd := .transactions, why := "List screen (on R9 fetches research/src/tv/r9/ilaws_*): Tuvalu legislation database (tuvalu-legislation.tv/cms, Acts and subsidiary legislation by year)." }],
    notes := ["TV 2026: kernel 2.10.0 dated model; family statuses in TvGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => TvGlobal.G2Company3.notes26 g ++ TvGlobal.G2Company2.notes26 g ++ [] }

def model : GlobalModel := TvGlobal.model.forYear plan

#guard (TvGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end TvGlobal.Y2026

namespace TvGlobal
open TaxKernel TaxKernel.Global

/-- TV with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end TvGlobal
