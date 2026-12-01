import TaxKernel.Global2
import SbGlobal.Model

/-!
# SB: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 4400 stamp duty on transfers | same: IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 not |
| 5112 Sales tax (Cap. 125) | same: IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 not |
-/

namespace SbGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SbGlobal.model.families.filter fun f => ["4400 stamp duty on transfers", "5112 Sales tax (Cap. 125)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Non-resident withholding tax (Cap. 123 s. 34, s. 36)", "Income tax on companies"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4400 stamp duty on transfers" => .replace ((SbGlobal.model.families.filter (·.name == "4400 stamp duty on transfers")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Non-resident withholding tax (Cap. 123 s. 34, s. 36)", "Income tax on companies"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, none enacted). Stamp Duty Act Cap. 126 not amended." } })
  | "5112 Sales tax (Cap. 125)" => .replace ((SbGlobal.model.families.filter (·.name == "5112 Sales tax (Cap. 125)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Non-resident withholding tax (Cap. 123 s. 34, s. 36)", "Income tax on companies"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, none enacted). Sales Tax Act Cap. 125 not amended." } })
  | "1200 corporate income tax and withholding" =>
    .same "List screen: Parliament's Acts-by-year data lists for 2025 and 2026 only appropriation Acts and the National Building Standards, Public Service and Special Economic Zones Acts 2025 (zone incentives, not modelled); IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, none enacted). Customs and excise orders not screened. Company income tax (30 %) not amended. (B)"
  | "1100 Withholding on resident dividends and interest (Income Tax Act Cap. 123 ss. 36, 36B) (Y3)" => .replace [SbGlobal.Y3Income5.family26]
  | "5112 Goods tax (K4)" => .replace [SbGlobal.K4Attr1.family26]  -- rc 1 Dec 2026: 2026 levies (other and recreation goods taxed, medicines exempt: First Schedule item 1); 2025 evidence: ": Goods Tax Act Cap. 122 s. 69 (rate in the Second Schedule, amendable by Ministerial order) with the Goods Tax (Second Schedule) (Amendment) Order 2019 (L.N. 73 of 28.8.2019): imported goods 15 %, prescribed locally manufactured goods 10 %, rice 5 %; the sale value of imported goods is 130 % of the customs value plus customs duty (s. 30 of the reprint as in force 5.2.2024). Both years: IRD's tax legislation page lists no goods tax order after 2019 and Parliament's Acts lists for 2025 and 2026 hold no tax Act (screen), so the 2019 table applies in 2025 and 2026. (texts read)."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, none enacted). Income Tax Act Cap. 123 rates not amended",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, n ..." }, { oecd := .payroll, why := "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, n ..." },
               { oecd := .wealth, why := "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, n ..." },
               { oecd := .estate, why := "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, n ..." }] ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: RW2: no national recurrent property tax: the national tax statutes are the Income Tax, Goods Tax, Sales Tax, Stamp Duties, Customs and Excise Acts, with no property or land-value tax Act in the IRD legislation list or in the 2025-26 Acts lists (R9 screen). Honiara City Council levies a rates charge under its own Act; its rates were not found and are not modelled. Same in 2025 and 2026." }],
    notes := ["SB 2026: kernel 2.10.0 dated model; family statuses in SbGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => SbGlobal.K4Attr1.notes26 g ++ SbGlobal.Y3Income5.notes26 g ++ [] ++ droppedNotes args g }

def model : GlobalModel := SbGlobal.model.forYear plan

#guard (SbGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end SbGlobal.Y2026

namespace SbGlobal
open TaxKernel TaxKernel.Global

/-- SB with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end SbGlobal
