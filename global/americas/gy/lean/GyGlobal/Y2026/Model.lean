import GyGlobal.Model
import TaxKernel.Global2
import GyGlobal.Y2026.PitLine

/-!
# Guyana: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/gy.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/gy_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (A, Act No. 3 of 2026) | Y2026/PitLine.lean, Y2026/Pit/ |
| 4200 individuals | not levied (A) | absent |
| VAT, CIT, others | unknown (Act No. 3 of 2026 amends VAT Schedules from 16.2.2026 and CTA s. 7 exemptions: not built) | |
-/

namespace GyGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- Fiscal Enactments (Amendment) Act 2026 (No. 3 of 2026, Official Gazette Legal Supplement A, 17 February 2026)
s. 3: Corporation Tax Act Cap. 81:03 s. 7 gains paragraphs «(v) the income arising from agriculture and
agro-processing; (w) the income arising from child care services and elderly care services»; s. 1 (2): «with respect
to and from the year of income commencing on the 1st January, 2026». Read from `company.sector`: agriculture,
agroProcessing, childCare, elderlyCare (the whole profit of the line is taken as that income). Rates of s. 10 (1) and
the s. 39 withholding as in 2025. -/
def gyCorp26 : SectorCorp :=
  { GyGlobal.Corporate.gyCorp with
    bySector := GyGlobal.Corporate.gyCorp.bySector ++ [
      { sectors := ["agriculture", "agroProcessing", "childCare", "elderlyCare"],
        rule := { regime := { name := "Corporation tax (income exempt under s. 7 (v), (w))", sched := Schedule.flat 0 } },
        statute := "Corporation Tax Act Cap. 81:03 s. 7 (v), (w) (Act No. 3 of 2026 s. 3, from the year of income 2026): income from agriculture and agro-processing, child care and elderly care services exempt" }] }

def citF26 : Family := gyCorp26.family "Corporation tax" GyGlobal.Corporate.wht

open AmerCommon in
/-- GY 0 (builder Z3): the 2025 withStack family rebuilt on the 2026 PIT (PATTERN 2): charge = the 2026 income tax with the stacked income less without it. -/
def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((GyTax26.country.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: Income Tax Act Cap. 81:01 as amended by the Fiscal Enactments (Amendment) Act 2026: allowance and 25 % band from the year of income 2026 (research gy 0, reviewer R9, B): the stacked tax follows the 2026 PIT (builder Z3)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 NIS employer" =>
    .same "PwC WWTS Guyana, Corporate - Other taxes (last reviewed 2.6.2026, after the Budget 2026 measures R9 screened): NIS on monthly earnings up to GYD 280,000 (weekly GYD 64,615) at 8.4 % employer and 5.6 % employee, as modelled (ceiling since January 2020). Grade B. (builder B13, B)"
  | "1200 Corporation tax" => .replace [citF26]
  | "4200 Property tax on net property (companies) (reviewer K3)" => .same "Reviewer R21 (NEEDS25): PwC WWTS Guyana corporate other taxes, reviewed 15.7.2025 (an archived copy 10.9.2025) and 2.6.2026: the same table for companies, payable on 30 April on net property at the end of the year: first GYD 40 million 0 %, next 20 million 0.5 %, remainder 0.75 %. Budget 2026 measures (R9) do not touch it. Grade B. (reviewer K3)"
  | "1100 capital income and gains stacked on the 1.x model" => .replace [capF26]
  | "Value-Added Tax" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Fiscal Enactments (Amendment) Act 2026 (No. 3 of 2026, Gazette 17. 2. 2026) ss. 1 (2), 2: from the year of income 2026, ss. 8, 20 (1) (a), 60 (1) (a) 1,680,000 and ss. 36, 36A 3,360,000 (A); 1.x copy GyGlobal/Y2026/Pit (build/b2/gy_patch26.py); NIS 2026 not read (C)",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "Budget 2026 complete list of measures (reviewer R9): Budget Speech 2026 ch. 6 \"Measures\" (pp. 92-100): corporate taxes removed for agriculture and agro-processing (6.4) and for child-care and elderly ... (builder B14)" }, { oecd := .wealth, why := "individuals are exempt from the Property Tax Act from the year of income 2025 (Fiscal Enactments (Amendment) Act 2026 ss. 1 (4), 5: Cap. 81:21 s. 6 (1) (y)); the tax on companies' net property is not modelled" }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: Reviewer R21 (NEEDS25): not levied in 2025 and 2026: PwC WWTS Guyana individual other taxes, reviewed 15.7.2025 (an archived copy 7.11.2025) and 2.6.2026, both state that Guyana does not impose inheritance, estate or gift taxes. Grade B. (reviewer F1)" }],
    notes := ["Guyana 2026: kernel 2.10.0 dated model; family statuses in GyGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => GyGlobal.K3Wealth14.notes26 g ++ [] ++ (if g.entity == .company then ["2026: the removal of corporation tax for agriculture, agro-processing, child-care and elderly-care companies (Budget 2026 measures 6.4, 6.32; Fiscal Enactments (Amendment) Act 2026, CTA Cap. 81:03 s. 7) is not modelled: such a company is taxed at its s. 10 (1) rate here"] else []) }

def model : GlobalModel := GyGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GyGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard ((GyGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [capF26.name]
#guard model.year == "2026"

end GyGlobal.Y2026

namespace GyGlobal
open TaxKernel TaxKernel.Global

/-- Guyana with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end GyGlobal
