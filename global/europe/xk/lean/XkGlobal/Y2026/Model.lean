import TaxKernel.Global2
import XkGlobal.Model
import XkGlobal.Y2026.Req40GoldVat
import XkGlobal.Y2026.Req54AdminPenalty

/-!
# XK: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5111 Tatimi mbi vlerën e shtuar | same: PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for  |
| 1200 Tatimi në të ardhurat e korporatave | same: PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for  |
| 1200 Withholding tax (dividends, services) | same: PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for  |
| 2200 employer contributions | same: PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for  |
-/

namespace XkGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Tatimi mbi vlerën e shtuar" =>
    .same "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). VAT 18 %, 8 % list and EUR 30 000 registration threshold as in 2025 (PwC corporate other taxes 7.8.2026); 05/L-037 not amended 2025-26."
  | "1200 Tatimi në të ardhurat e korporatave" =>
    .same "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals).; PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals)."
  | "1200 Withholding tax (dividends, services) (8)" =>
    .same "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals)."
  | "2200 employer contributions (gap)" =>
    .same "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). Employer pension contribution 5 % (04/L-101 not amended 2025-26"
  | "5200 Taksa rrugore dhe ekologjike e automjeteve (F2)" => .same "unchanged in 2026: no law of 2025-26 amends 04/L-117 (kosovo-law laws.csv screened to 10.11.2026; PwC Kosovo 7.8.2026)"
  | "1100 Gains of individuals on shares and property (disposals) (F3)" => .replace [XkGlobal.F3Stack0.family26 (base)]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). PIT 0 % to EUR 3 000, 8 % to 5 400, 10 % above (PwC 7.8.2026) = the 1.x schedule (05/L-028 neni 6 as replaced by 08/L-142); employee pension 5 % unchanged.",
    families := familyYear,
    extra := [XkGlobal.Y2026.Req40GoldVat.family, XkGlobal.Y2026.Req54AdminPenalty.family],
    absent := [{ oecd := .wealth, why := "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). \"There are no net wealth/worth taxes in Kosovo\" (PwC individua ..." },
               { oecd := .estate, why := "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals)." }] ++ [{ oecd := .transactions, why := "4400: no real-estate transfer tax and no stamp tax in 2026: kosovo-law screen of every law to 10.11.2026 (none touches 06/L-005) and PwC Kosovo 7.8.2026" }],
    notes := ["XK 2026: kernel 2.10.0 dated model; family statuses in XkGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => XkGlobal.F3Stack0.notes26 (base) args g ++ XkGlobal.F2Vehicles6.notes26 g ++ XkGlobal.Y2026.Req40GoldVat.notes g ++ XkGlobal.Y2026.Req54AdminPenalty.notes g }

def model : GlobalModel := XkGlobal.model.forYear plan

#guard (XkGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end XkGlobal.Y2026

namespace XkGlobal
open TaxKernel TaxKernel.Global

/-- XK with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end XkGlobal
