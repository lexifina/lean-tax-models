import SlGlobal.Model
import SlGlobal.Y2026.Consumption
import SlGlobal.Y2026.Corporate

/-!
# SL: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same: WTO IDB applied tariff notified for 2026 (HS 2022, member C694) read --year 2026 (cache customs/ |
-/

namespace SlGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SlGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Final withholding tax on dividends paid to residents (15 %)", "Final withholding tax on interest paid to residents (15 %)", "Withholding on payments to non-residents", "Corporate income tax", "NASSIT employer contribution (10 %)", "Stamp duty on conveyances and other assignments of property other than financial instruments (1 % of the consideration)", "Goods and Services Tax", "Excise cigarettes", "Excise diesel", "Excise petrol", "Excise wine 10-20 % (local)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .replace ((SlGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Final withholding tax on dividends paid to residents (15 %)", "Final withholding tax on interest paid to residents (15 %)", "Withholding on payments to non-residents", "Corporate income tax", "NASSIT employer contribution (10 %)", "Stamp duty on conveyances and other assignments of property other than financial instruments (1 % of the consideration)", "Goods and Services Tax", "Excise cigarettes", "Excise diesel", "Excise petrol", "Excise wine 10-20 % (local)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C694) read --year 2026 (cache customs/cache/idb/C694_2026, 73 requests) for the 22 HS6 of customs/packs/sl.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C694): 50 ..." } })
  | "4400 Stamp duty on conveyances and other assignments of property other than financial instruments (1 % of the consideration)" =>
    .same "Finance Act 2026 (Act No. 1 of 2026, in operation 1.1.2026) read in full (ss. 1-38 and the fees Schedule), and the NRA Tax Laws page lists only the Finance Acts 2025 and 2026 for 2025-26 (the FA 2025 is in the 2025 model)."
  | "1100 Final withholding tax on dividends paid to residents (15 %)" =>
    .same "FA 2026 s. 13 (b) amends First Schedule Part IV only for rent (10 -> 15 %); the dividend rate (15 %) and ss. 118, 124 are untouched."
  | "1100 Final withholding tax on interest paid to residents (15 %)" =>
    .same "FA 2026 s. 13 (b) amends First Schedule Part IV only for rent (10 -> 15 %); the interest rate (15 %) and ss. 119, 124 are untouched."
  | "2200 NASSIT employer contribution (10 %)" =>
    .same "NASSIT Contributions page, fetched 21.11.2026: employer adds 10 % of earnings, employee 5 %, no ceiling stated; the FA 2026 does not touch the NASSIT Act 2001."
  | "5111 Goods and Services Tax" =>
    .replace [SlGlobal.Y2026.vat26]
  | "5121 Excise duty" =>
    .replace [SlGlobal.Y2026.excise26]
  | "1200 Corporate income tax" =>
    .replace [SlGlobal.Y2026.corporate26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Part I (individual scale 0/15/20/25/30 % with NLe 7,200 / 14,400 / 21,600 / 28,800 bands) is untouched; s. 38 (retirement contributions) untouched.",
    families := familyYear,
    absent := [],
    notes := ["SL 2026: kernel 2.10.0 dated model; family statuses in SlGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (SlGlobal.Y2026.consumptionNotes26 g ++ SlGlobal.Y2026.corporateNotes26 g) }

def model : GlobalModel := SlGlobal.model.forYear plan

#guard (SlGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end SlGlobal.Y2026

namespace SlGlobal
open TaxKernel TaxKernel.Global

/-- SL with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end SlGlobal
