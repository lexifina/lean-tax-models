import UzGlobal.Model
import UzGlobal.Y2026.Property
import UzGlobal.Y2026.Consumption
import TaxKernel.Global2.MultiYear

/-!
# Uzbekistan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: (Tax Code as in force, lex.uz; ЗРУ-1104/1108).

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (art. 381) |
| 1200 corporate + withholding, 2200 social tax | unchanged |
| 5111 VAT, 5121 excise | VAT kept; cigarettes 340 000 / 365 000, beer 5 000 / 3 000 by date; spirits and wine C | `Y2026.Consumption` |
| capital income, property tax | unknown |
-/

namespace UzGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "Tax Code art. 337 (15 %) not amended in its general rate (parts 12-13 added by ЗРУ-1104/1108 for high-tech producers and switching turnover-tax payers); art. 353 no 2025-26 amendment note (lex.uz text in force)"
  | "2200 employer social contributions" =>
    .same "Tax Code art. 405 (social tax 12 %): no 2025-26 amendment note (lex.uz text in force)"
  | "5111 НДС, 5121 акцизный налог" => .replace UzGlobal.Y2026.consumptionFamilies26
  | "1100 capital income (final/schedular)" =>
    .same "Tax Code art. 381 part 2: dividends and interest 5 %, no 2024-26 amendment note in the lex.uz consolidated text fetched 2026-11-22"
  | "4100 recurrent taxes on immovable property" => .replace UzGlobal.Y2026.Property.families26
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Tax Code art. 381 (12 %; dividends and interest 5 %): no 2025-26 amendment note in the lex.uz text in force",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Not levied in 2026: not levied in 2026: Tax Code art. 17 (lex.uz current Russian text fetched 2026-11-22, unofficial translation) lists every tax: VAT, excise, profit tax, PIT, subsoil, water, property, land and social tax (last amended by ЗРУ-741 of 2" },
               { oecd := .wealth, why := "Not levied in 2026: not levied in 2026: Tax Code art. 17 (lex.uz current Russian text fetched 2026-11-22, unofficial translation) lists every tax: VAT, excise, profit tax, PIT, subsoil, water, property, land and social tax (last amended by ЗРУ-741 of 2" },
               { oecd := .estate, why := "Not levied in 2026: not levied in 2026: Tax Code art. 17 (lex.uz current Russian text fetched 2026-11-22, unofficial translation) lists every tax: VAT, excise, profit tax, PIT, subsoil, water, property, land and social tax (last amended by ЗРУ-741 of 2" }],
    notes := ["Uzbekistan 2026: kernel 2.10.0 dated model; family statuses in UzGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => UzGlobal.Y2026.unsupported26 g ++ UzGlobal.Y2026.Property.unsupported26 g }

def model : GlobalModel := UzGlobal.model.forYear plan

#guard UzGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end UzGlobal.Y2026

namespace UzGlobal
open TaxKernel TaxKernel.Global

/-- Uzbekistan with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end UzGlobal
