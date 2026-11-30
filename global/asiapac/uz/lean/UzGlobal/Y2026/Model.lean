import UzGlobal.Model
import UzGlobal.Y2026.Corporate
import UzGlobal.Y2026.Property
import UzGlobal.Y2026.Consumption
import UzGlobal.Y2026.VatAdjust
import TaxKernel.Global2.MultiYear

/-!
# Uzbekistan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: (Tax Code as in force, lex.uz; ЗРУ-1104/1108).
-/

namespace UzGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" => .replace UzGlobal.Y2026.Corporate.families26
  | "2300 individual entrepreneur social tax" => .replace [UzGlobal.Social.proprietorFamily 2026]
  | "2200 employer social contributions" =>
    .same "Tax Code art. 405 (social tax 12 %): no 2025-26 amendment note (lex.uz text in force)"
  | "5111 НДС, 5121 акцизный налог" => .replace UzGlobal.Y2026.consumptionFamilies26
  | "1100 capital income (final/schedular)" =>
    .same "Tax Code art. 381 part 2: dividends and interest 5 %, no 2024-26 amendment note in the lex.uz consolidated text"
  | "4100 recurrent taxes on immovable property" => .replace UzGlobal.Y2026.Property.families26
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    -- Art. 385(3)(1), ZRU-1108: "chiqarilish sanasi — 2026-yil 1-yanvar".
    -- Set the rule year even when nested household input omits its own year.
    pit := .line (fun _ c => (UzTax.out { c with year := 2026 }).toJson)
      "Tax Code arts. 381, 385(3)(1), 394; ZRU-1108 removes the individual-entrepreneur annual-declaration category from 2026-01-01",
    families := familyYear,
    extra := [UzGlobal.Y2026.VatAdjust.family],
    absent := [{ oecd := .payroll, why := "Not levied in 2026: Tax Code art. 17 (lex.uz consolidated text) lists every tax: VAT, excise, profit tax, PIT, subsoil, water, property, land and social tax" },
               { oecd := .wealth, why := "Not levied in 2026: Tax Code art. 17 (lex.uz consolidated text) lists every tax: VAT, excise, profit tax, PIT, subsoil, water, property, land and social tax" },
               { oecd := .estate, why := "Not levied in 2026: Tax Code art. 17 (lex.uz consolidated text) lists every tax: VAT, excise, profit tax, PIT, subsoil, water, property, land and social tax" }],
    notes := ["Uzbekistan 2026: kernel 2.10.0 dated model; family statuses in UzGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => UzGlobal.Y2026.unsupported26 g ++ UzGlobal.Y2026.Property.unsupported26 g ++ UzGlobal.Social.unsupported args g ++ UzGlobal.Y2026.VatAdjust.unsupported g }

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
