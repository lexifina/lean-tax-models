import TaxKernel.Global2
import VcGlobal.Model
import VcGlobal.Y2026.Social

/-!
# VC: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 1200 Corporation tax | same: Corporation tax not touched.; Withholding on payments to non-residents not touched. |
| 4100 property tax | same: Property tax rates unchanged; a national revaluation is to start (the 2013 valuation list remains in force until a new l |
-/

namespace VcGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((VcGlobal.model.families.filter fun f => ["1200 Corporation tax", "4100 property tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["National Insurance (employer)", "Value Added Tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Corporation tax" => .replace ((VcGlobal.model.families.filter (·.name == "1200 Corporation tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["National Insurance (employer)", "Value Added Tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Corporation tax not touched.; Withholding on payments to non-residents not touched." } })
  | "4100 property tax" => .replace ((VcGlobal.model.families.filter (·.name == "4100 property tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["National Insurance (employer)", "Value Added Tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Property tax rates unchanged; a national revaluation is to start (the 2013 valuation list remains in force until a new list is ordered under the Valuation and Rating Act 2012)." } })
  | "2200 National Insurance employer" =>
    .replace VcGlobal.Y2026.Social.families
  | "4400 Stamp duty and transfer taxes on real property (F2)" => .same "Deloitte Highlights 2026 (updated January 2026; the 2025 edition is not published for this country) gives the law at the start of 2026;'s screen of the budget statements (2026, and FY2025/26 where listed) found no measure on it, so the 2025 value is read as the same: transfer tax on the sale of immovable property 5 % for both the buyer and the seller. The Aliens Land Holding licence is outside this source."
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

/-- Read gov.vc NIS release4118: employee6.5% from1January2026. The liveNISguide supplies62400annualceiling.
The old PIT stub has no employee contribution; the separate MF family supplies income tax on both keys. -/
def employeeNis26 (c : Canon) : Int :=
  (c.adults.map (fun a => divR .down (min (pos a.wages) 62400 * 650) BP)).foldl (· + ·) 0

def employeePit26 (args : List String) (c : Canon) : Lean.Json :=
  let o := VcTax.country.computeWith args c
  ({ o with employeeSocial := employeeNis26 c } : Out).toJson

#guard employeeNis26 { id := "e", adults := [{ wages := 50000 }] } == 3250
#guard employeeNis26 { id := "e", adults := [{ wages := 100000 }] } == 4056
#guard employeeNis26 { id := "e", adults := [{ wages := 0 }] } == 0

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line employeePit26 "Read officialgov.vc NISrelease4118: employee6.5% effective1January2026;62400annualceiling fromheldliveNIS EmployersGuide. OldPITstub had0employeeSocial;2026nowcomputesit peradult. Income tax remains inMFfamily atcarriedforward25000allowance/10-20-28% bands,2026unverified; NISdeductibility andnonstandardmembershipnotread",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "Complete list of 2026 budget measures: Budget Address 2026 \"Revenue Measures\": a 20 % cut in import concessions by tighter eligibility (no rate change); property registration and a nati ..." },
               { oecd := .wealth, why := "Complete list of 2026 budget measures: Budget Address 2026 \"Revenue Measures\": a 20 % cut in import concessions by tighter eligibility (no rate change); property registration and a nati ..." }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: not levied in 2025 and 2026: Deloitte Highlights 2026 (updated January 2026; the 2025 edition is not published for this country) gives the law at the start of 2026;'s screen of the budget statements (2026, and FY2025/26 where listed) found no measure on it, so the 2025 value is read as the same: \"There is no inheritance tax or estate tax.\"." }],
    notes := ["VC 2026: kernel 2.10.0 dated model; family statuses in VcGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => VcGlobal.F2Property16.notes26 g ++ VcGlobal.Capital.interestAssessmentNotes g ++ VcGlobal.Consumption.electricityVatNotes g ++ VcGlobal.Transfers.missingPropertyValueNotes g ++ VcGlobal.Corporate.lossScopeNotes g ++ VcGlobal.Corporate.entityIncomeNotes g ++ droppedNotes args g ++ (VcGlobal.Y2026.Social.notes26 g) }

def model : GlobalModel := VcGlobal.model.forYear plan

#guard (VcGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end VcGlobal.Y2026

namespace VcGlobal
open TaxKernel TaxKernel.Global

/-- VC with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end VcGlobal
