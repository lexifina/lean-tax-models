import WsGlobal.Model

/-!
# Samoa: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (incomplete) |
| 5121 Excise tax (cigarettes) | same: no later amending Act found |
| all other families | unknown (incomplete) |
-/

namespace WsGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((WsGlobal.model.families.filter fun f => ["5121 Excise tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Final withholding on interest (15 %)", "Withholding tax on payments to non-residents", "Income tax on companies", "Stamp duty on conveyances (Schedule item 10)", "Value added goods and services tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise tax" => .replace ((WsGlobal.model.families.filter (·.name == "5121 Excise tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Final withholding on interest (15 %)", "Withholding tax on payments to non-residents", "Income tax on companies", "Stamp duty on conveyances (Schedule item 10)", "Value added goods and services tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: no later Excise Tax Rates amendment in the 2025 re-upload set of samoa acts (ws 3): cigarettes $296.96 per 1000" } })
  | "1100 rental income allocation" => .same "Income Tax Act 2012 ss 9, 16, 41; Schedule 1(1), Revenue IS01 republished October 2026"
  | "1100 dated wage receipts" => .same "Income Tax Act 2012 ss 59-61 and Schedule 1(7); Revenue IS02 republished October 2026"
  | "1200 corporate income tax and withholding" =>
    .same "Budget screen: the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Inc ...; Budget screen: the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Inc ..."
  | "1100 capital income (final/schedular)" =>
    .same "MfR IS01 (republished 9.10.2026): dividends paid by a resident company are not taxed in the shareholder’s hands; final 15 % on interest to resident individuals not touched."
  | "4400 transfer duties on property" =>
    .same "Budget screen: the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates maintained in both; the only new measures are a Waste Levy on selected imports (PET bottles, aluminium can ..."
  | "5111 Value Added Goods and Services Tax" =>
    .same "Budget screen: the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates maintained in both; the only new measures are a Waste Levy on selected imports (PET bottles, aluminium can ..."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "ACC levy: neither Budget Address lists any change to it.",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Budget screen: the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates mainta ..." }, { oecd := .propertyRecurrent, why := "Budget screen: the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates mainta ..." }, { oecd := .wealth, why := "Budget screen: the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates mainta ..." }, { oecd := .estate, why := "Budget screen: the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates mainta ..." }, { oecd := .sscEmployer, why := "Budget screen: the Revenue Measures sections of the Budget Addresses FY2025/26 and FY2026/27 are the complete lists of tax measures for 2026: existing VAGST and Income Tax rates mainta ..." }],
    notes := ["Samoa 2026: kernel 2.10.0 dated model; family statuses in WsGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (WsGlobal.Consumption.unsupportedExcise g) ++ (WsGlobal.Capital.unsupported args g) ++ (WsGlobal.Corporate.unsupported args g) ++ (WsGlobal.Social.unsupported args g) ++ (WsGlobal.Property.shareTransferNotes g) }

def model : GlobalModel := WsGlobal.model.forYear plan

#guard (WsGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end WsGlobal.Y2026

namespace WsGlobal
open TaxKernel TaxKernel.Global

/-- Samoa with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end WsGlobal
