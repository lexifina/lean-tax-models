import RoGlobal.Model
import RoGlobal.Y2026.Wht
import RoGlobal.Y2026.PitLine
import RoGlobal.Y2026.Consumption
import RoGlobal.Y2026.Other
import RoGlobal.Y2026.Property

/-!
# Romania: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed: dividends 16 % | 1.x dividendRate2026 |
| TVA | unchanged 21/11 % all year (B) | Y2026/Consumption.lean |
| CIT | unchanged | |
| 1100 securities gains | annual regime 10 % unchanged; intermediary 3/6 % regime not applied | .same |
| 4100 residential buildings | rate range unchanged; taxable value (input) table replaced | .same |
| high-value residential buildings/cars | read: 0.9% above statutory thresholds from1Jan2026 | Y2026/Property.lean |
| others | status by family | |
-/

namespace RoGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impozit pe profit" =>
    .same "TEDB CIT 2026: 16 % profit tax unchanged in the rate section (secondary)"
  | "5111 TVA (two rate periods)" => .replace RoGlobal.Y2026.Consumption.families
  | "5121 Accize armonizate (bere, vin, alcool, carburanți)" => .replace [RoGlobal.Y2026.Consumption.accF26]
  | "2200/3000 employer contributions" =>
    .same "(Portal Legislativ, consolidated form 18.10.2026): art. 220^3 alin. (1) 2,25 %, no amendment note after 2017."
  | "5200 Impozitul pe mijloacele de transport (11)" => .replace RoGlobal.Y2026.Other.families
  | "1100 Impozit pe câștigul din transferul titlurilor de valoare" =>
    .same "Codul fiscal art. 64 (1) 10 % (last amended 2018), art. 96 (2023) and art. 119 (2024): no 2025-26 amendment in the consolidated form 18.10.2026 (Portal Legislativ); art. 97 (8^1) intermediary regime 3 %/6 % from 1.1.2026 (Legea 239/2025 art. XII pct. 12) not applied"
  | "4100 Impozit pe clădiri rezidențiale (local rate input, framework pass)" =>
    .same "Codul fiscal art. 457 (1) 0,08-0,2 % unchanged in the consolidated form 18.10.2026 (Portal Legislativ); (1^1) rate not below the 2025 rate, (2) table replaced, (7)-(9) repealed (Legea 239/2025 art. XII pct. 27-29, from 1.1.2026), (6^1) age reductions (OUG 9/2026, from 27.2.2026) set the taxable value and the local rate, inputs here"
  | "1200 Impozit pe veniturile obținute din România de nerezidenți (9)" =>
    .replace RoGlobal.Y2026.Wht.families
  | "4100 Impozitul special pe bunurile de valoare mare" => .replace [RoGlobal.Y2026.Property.hvF]
  | _ => .unknown

set_option linter.unusedVariables false in
/-- 2026 notes of the 1100 gains and 4100 building families kept .same -/
def capProp26 (args : List String) (g : CanonGlobal) : List String :=
  (if g.disposals.any (fun d => d.kind.isShares || d.kind == .bonds) then ["1100 2026: securities gains are taxed as the annual net gain at 10 % (Codul fiscal art. 64 (1), 96, 119); transfers through Romanian intermediaries are taxed at source at 3 % (held 365 days or more) or 6 % per gain, final, losses not carried (art. 97 (8^1)-(8^5), Legea 239/2025, from 1.1.2026): not applied, the input does not say who holds the account"] else [])
  ++ (if g.disposals.any (·.kind.isRealEstate) then ["1100 the tax on real estate transfers (Codul fiscal art. 111) is not modelled"] else [])
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])
  ++ RoGlobal.Property.hvNotes g
  ++ RoGlobal.Property.lfw4100P0.unknown g
  ++ (if g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && a.assessed < 0) then ["4100 2026: the market value stands for the art. 457 taxable value (no `assessed` value given; the art. 457 (2) table of Legea 239/2025 is not applied)"] else [])

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Codul fiscal 10 % flat unchanged; dividends distributed from 2026 at 16 % (TEDB 2026 PIT/dividend records, pit, secondary B; the 1.x dividendRate2026); wage law, minimum wage of 1.7.2026 and child allowance 2026 not read (1.x 2025 values, flagged): B",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (taxIds 497, 801, 806, 884, 3301, 494, 1301; none added or removed), so the 2025 heading-6000 reading carri ..." }, { oecd := .transactions, why := "\"There are no transfer taxes for companies for the transfer of property\"; only notary fees (PwC corporate other taxes 25.9.2026)." }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in Romania\" (PwC individual other taxes 25.9.2026)." }, { oecd := .estate, why := "\"No inheritance taxes apply in Romania, except in relation to transfer of real estate in certain circumstances. Gift taxes are not levied\" (PwC 25.9.2026)." }],
    notes := ["Romania 2026: kernel 2.10.0 dated model; family statuses in RoGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => RoGlobal.Consumption.unsupported args g ++ RoGlobal.Social.unsupported args g ++ RoGlobal.Y2026.Other.unsupported args g ++ capProp26 args g }

def model : GlobalModel := RoGlobal.Cover.wrapModel 2026 (RoGlobal.model0.forYear plan)

#guard (RoGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end RoGlobal.Y2026

namespace RoGlobal
open TaxKernel TaxKernel.Global

/-- Romania with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end RoGlobal
