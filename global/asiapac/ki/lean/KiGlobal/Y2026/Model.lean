import TaxKernel.Global2
import KiGlobal.Model

/-!
# KI: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|

-/

namespace KiGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((KiGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax on companies (Income Tax Act 1990) (F3)" => .replace [KiGlobal.F3Company2.family26]
  | "1200 Withholding tax on payments to non-residents (Income Tax Act 1990) (F3)" => .replace [KiGlobal.F3Company3.family26]
  | "5111 Value Added Tax" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "2026 measures: the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No income tax, excise, stamp duty or provident-fund measure. (Act text not read).",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "2026 measures: the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No in (B; resolved by hand: a complete list of 2026 budget measures with no such tax is enough for a not-levied head)" }, { oecd := .propertyRecurrent, why := "2026 measures: the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No in (B; resolved by hand: a complete list of 2026 budget measures with no such tax is enough for a not-levied head)" }, { oecd := .wealth, why := "2026 measures: the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No in (B; resolved by hand: a complete list of 2026 budget measures with no such tax is enough for a not-levied head)" }, { oecd := .estate, why := "2026 measures: the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No in (B; resolved by hand: a complete list of 2026 budget measures with no such tax is enough for a not-levied head)" }, { oecd := .sscEmployer, why := "2026 measures: the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No in (B; resolved by hand: a complete list of 2026 budget measures with no such tax is enough for a not-levied head)" }],
    notes := ["KI 2026: kernel 2.10.0 dated model; family statuses in KiGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => KiGlobal.F3Company3.notes26 g ++ KiGlobal.F3Company2.notes26 g ++ [] ++ droppedNotes args g }

def model : GlobalModel := KiGlobal.model.forYear plan

#guard (KiGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end KiGlobal.Y2026

namespace KiGlobal
open TaxKernel TaxKernel.Global

/-- KI with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end KiGlobal
