import AfGlobal.Model
import TaxKernel.Global2
import AfGlobal.Y2026.Cit
import AfGlobal.Y2026.Pit26

/-! # AF: 2026 year key
The 2025 rules are carried forward, 2026 unverified. Existing unsupported notes remain visible.
-/
namespace AfGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := AfGlobal.model
/-- Withholding tax on dividends (2 Dec 2026). Income Tax Law 2009 (Ministry of Finance consolidation, December 2016)
art. 45 (3): «Dividends paid in cash shall be taxable income of the recipient at the time of receipt»; art. 46 (1) 2:
legal persons formed under the laws of Afghanistan withhold «twenty percent tax from interest, dividends, royalties,
prizes, rewards, lotteries, bakhshishis (gratuities), bonuses, and service charges»; art. 46 (5): «Where the correct
amount of tax has been withheld ... it shall be deemed that the income tax on this source of income has been fully
satisfied». Household `dividends` are read as cash dividends of a company formed under Afghan law; the withholding is
taken as the tax on them. Art. 46 (6) (a natural person with more than one source files a return, the tax withheld
credited) is not computed. -/
def dividendWithholding (d : Int) : Int := divR .down (2000 * pos d) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dividendWithholding 200000 == 40000 ∧ dividendWithholding (-1) == 0

def dividendFamily26 : Family :=
  { name := "1100 Withholding tax on dividends", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company || g.household.dividends ≤ 0 then [] else
      [charge .pit "Withholding tax on dividends (20 %)" g.household.dividends pos dividendWithholding (event := "household")
        (level := .central) (bearer := .withheld)
        (statute := "Income Tax Law 2009 arts. 45 (3), 46 (1) 2, 46 (5): 20 % withheld by the paying legal person from dividends; the tax on that source is then satisfied")] }

def plan : YearPlan :=
  { year := 2026,
    -- rc 1 Dec 2026: the July 2026 package for natural persons (Y2026/Pit26.lean)
    pit := .line (fun args c => (AfGlobal.Y2026.Pit26.country.computeWith args c).toJson) "Income Tax Law 2009 art. 4 (3) to 11 July 2026; from 12 July 2026 (21 Saratan 1405) the Ministry of Finance package: exempt to AFN 10,000 a month, 2 % band abolished, 10 % to 100,000 and 15 % above (mof.gov.af release 12.7.2026; alemarahenglish.af 12.7.2026; Pajhwok 12.7.2026); year split by days 192/173",
    families := fun _ => .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    notes := ["AF: carried forward, 2026 unverified (Y26 y26b)"],
    -- rc 1 Dec 2026: income tax of legal persons (Y2026/Cit.lean); the 2025 grade-C company note is dropped for 2026
    extra := [AfGlobal.Y2026.Cit.family, dividendFamily26],
    keepUnsupported := false,
    unsupported := fun args g => AfGlobal.Consumption.unsupported args g ++ AfGlobal.Other.unsupported args g ++ AfGlobal.Y2026.Cit.notes g }
def model : GlobalModel := baseline.forYear plan
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == "2026"
#guard (baseline.families.filter plan.isUnknown).isEmpty
end AfGlobal.Y2026

namespace AfGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
end AfGlobal
