import TaxKernel.Global2
import VcGlobal.Model
import VcGlobal.Y2026.Social

/-!
# VC: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/vc.json` (rows of build/bB12/gap_snapshot.json) by builder B12. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/vc_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 1200 Corporation tax | same (B): Corporation tax not touched.; Withholding on payments to non-residents not touched. (builder B12, B) |
| 4100 property tax | same (B): Property tax rates unchanged; a national revaluation is to start (the 2013 valuation list remains in force until a new l |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 2 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.
-/

namespace VcGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((VcGlobal.model.families.filter fun f => ["1200 Corporation tax", "4100 property tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["National Insurance (employer)", "Value Added Tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Corporation tax" => .same "Corporation tax not touched.; Withholding on payments to non-residents not touched. (builder B12, B)"
  | "4100 property tax" => .same "Property tax rates unchanged; a national revaluation is to start (the 2013 valuation list remains in force until a new list is ordered under the Valuation and Rating Act 2012). (builder B12, B)"
  | "2200 National Insurance employer" =>
    .replace VcGlobal.Y2026.Social.families
  | "4400 Stamp duty and transfer taxes on real property (reviewer F2)" => .same "Reviewer R21 (NEEDS25): Deloitte Highlights 2026 (updated January 2026; the 2025 edition is not published for this country) gives the law at the start of 2026; reviewer R9's screen of the budget statements (2026, and FY2025/26 where listed) found no measure on it, so the 2025 value is read as the same: transfer tax on the sale of immovable property 5 % for both the buyer and the seller. The Aliens Land Holding licence is outside this source. Grade B. (reviewer F2)"
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

/-- NIS insurable earnings ceiling a year: NIS Employers' Guide: "Insurable earnings will correspond to all earnings up
to $62, 400.00 per year or $5,200 per month or $1,200 per week." -/
def nisCeiling26 : Int := 62400

/-- Read gov.vc NIS release4118: employee6.5% from1January2026. The liveNISguide supplies62400annualceiling.
The old PIT stub has no employee contribution; the separate MF family supplies income tax on both keys. -/
def employeeNis26 (c : HouseholdLine) : Int :=
  (c.adults.map (fun a => divR .down (min (pos a.wages) nisCeiling26 * 650) BP)).foldl (· + ·) 0

def employeePit26 (args : List String) (c : HouseholdLine) : Lean.Json :=
  let o := VcTax.country.computeWith args c
  ({ o with employeeSocial := employeeNis26 c } : Out).toJson

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employeeNis26 { id := "e", adults := [{ wages := 50000 }] } == 3250
#guard employeeNis26 { id := "e", adults := [{ wages := 100000 }] } == 4056
#guard employeeNis26 { id := "e", adults := [{ wages := 0 }] } == 0

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line employeePit26 "Read officialgov.vc NISrelease4118: employee6.5% effective1January2026;62400annualceiling fromheldliveNIS EmployersGuide. OldPITstub had0employeeSocial;2026nowcomputesit peradult. Income tax remains inMFfamily atcarriedforward25000allowance/10-20-28% bands,2026unverified; NISdeductibility andnonstandardmembershipnotread",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "Complete list of 2026 budget measures (reviewer R9): Budget Address 2026 \"Revenue Measures\": a 20 % cut in import concessions by tighter eligibility (no rate change); property registration and a nati ... (builder B12)" },
               { oecd := .wealth, why := "Complete list of 2026 budget measures (reviewer R9): Budget Address 2026 \"Revenue Measures\": a 20 % cut in import concessions by tighter eligibility (no rate change); property registration and a nati ... (builder B12)" }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: Reviewer R21 (NEEDS25): not levied in 2025 and 2026: Deloitte Highlights 2026 (updated January 2026; the 2025 edition is not published for this country) gives the law at the start of 2026; reviewer R9's screen of the budget statements (2026, and FY2025/26 where listed) found no measure on it, so the 2025 value is read as the same: \"There is no inheritance tax or estate tax.\" Grade B. (reviewer F1)" }],
    notes := ["VC 2026: kernel 2.10.0 dated model; family statuses in VcGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => VcGlobal.F2Property16.notes26 g ++ VcGlobal.Capital.interestAssessmentNotes g ++ VcGlobal.Consumption.electricityVatNotes g ++ VcGlobal.Transfers.missingPropertyValueNotes g ++ VcGlobal.Corporate.lossScopeNotes g ++ VcGlobal.Corporate.entityIncomeNotes g ++ droppedNotes args g ++ (VcGlobal.Y2026.Social.notes26 g) }

def model : GlobalModel := VcGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (VcGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end VcGlobal.Y2026

namespace VcGlobal
open TaxKernel TaxKernel.Global

/-- VC with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end VcGlobal
