import KgGlobal.Model
import KgGlobal.Y2026.Families
import TaxKernel.Global2.MultiYear

/-!
# Kyrgyzstan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged |
| 1200 CIT | unchanged (WHT filtered out) |
| 5111 VAT | unchanged (sales tax, excise filtered out) |
| 1100, 2200 | unknown |
| 3000, 4200, 4300, STT | not levied |
-/

namespace KgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((KgGlobal.model.families.filter fun f => ["1200 corporate income tax and withholding", "5111 НДС, 5112 налог с продаж, 5121 акцизы"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Налог на доход иностранной", "Налог с продаж", "Акциз"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "НК КР ст. 240 (1) 10 % (Tax Code of 18 Jan 2022, consolidated text of 2026-11-03, kyrgyzstan-law) (A); ст. 249(2) items 1, 3, 4 (10 % on non-residents' dividends, interest, royalties, services) identical in ed. 44293 and after Law No. 262"
  | "5111 НДС, 5112 налог с продаж, 5121 акцизы" => .replace ((KgGlobal.model.families.filter (·.name == "5111 НДС, 5112 налог с продаж, 5121 акцизы")).map KgGlobal.Y2026.Families.consumption26Of)
  | "1100 capital income (final/schedular)" => .replace [KgGlobal.Y2026.Families.capital26]
  | "2200 employer social contributions" =>
    .same "Law on tariffs of insurance contributions art. 2 general employer tariff (17.25 %) not touched by Law No. 262 art. 7 (from 1.1.2026; it rewrites arts. 2-1, 6, 9 and repeals 7(1)); the Tariffs law text itself is not in kyrgyzstan-law, Law No. 145 of 6.8.2026 not read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    extra := [KgGlobal.Y2026.Families.gift26],
    pit := .same "НК КР ст. 197 in the Tax Code of 18 Jan 2022, consolidated text of 2026-11-03 (kyrgyzstan-law): headline 10 % unchanged; the 1 % rate for persons working through a tax agent's information system (ст. 197 (3) 1) is not in the 1.x (as for 2025, FIXES_2025); employee tariffs read in the official tax-authority Tariffs Law, art. 2-2(2), version 2026-07-22: 10 % ordinary, 8 % state pensioner, 2 % pensioner at a homeowners association from 2026 (Law 243 arts. 11(1), 17); special disability and other categories not modelled",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Not levied in 2026: not levied in 2026: Tax Code of 18 Jan 2022 art. 37 (kyrgyzstan-law, consolidated text of 2026-11-03, statya-037.md; last amended by Law No. 136 of 23.07.2024) lists every tax: income tax, profit tax, VAT, excise, subsoil taxes, sales tax (" },
               { oecd := .wealth, why := "Not levied in 2026: Tax Code art. 37 (Tax Code of 18 Jan 2022, consolidated text of 2026-11-03 (kyrgyzstan-law)) lists every tax; no net wealth tax" },
               { oecd := .estate, why := "Not levied in 2026: Tax Code art. 37 (Tax Code of 18 Jan 2022, consolidated text of 2026-11-03 (kyrgyzstan-law)) lists every tax; no inheritance or gift tax" }],
    notes := ["Kyrgyzstan 2026: kernel 2.10.0 dated model; family statuses in KgGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => KgGlobal.Social.unsupported args g }

def model : GlobalModel := KgGlobal.model.forYear plan

#guard KgGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end KgGlobal.Y2026

namespace KgGlobal
open TaxKernel TaxKernel.Global

/-- Kyrgyzstan with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end KgGlobal
