import RoGlobal.Model
import RoGlobal.Y2026.Wht
import RoGlobal.Y2026.PitLine
import RoGlobal.Y2026.Consumption
import RoGlobal.Y2026.Other
import RoGlobal.Y2026.Property
import RoGlobal.Y2026.InterestCap
import RoGlobal.Y2026.Req69InterestCap
import RoGlobal.Y2026.Req87MonumentLandTax

/-!
# Romania: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ro.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ro_cfg.json`.
Annual securities correction: global/owners/RO/year2026_model.annual.json, rendered by
global/owners/RO/generate_year_model.py from the recovered single-file template.
Monthly wage correction: global/owners/RO/year2026_model.wage.json (same recovered generator).
Personal immovable sales: global/owners/RO/year2026_model.immovable.json via generate_immovable_year.py.
Immovable succession: global/owners/RO/year2026_model.succession.json (same recovered generator).
Both-year succession: global/owners/RO/year2026_model.succession_both.json; normative edition throughHG602/2025 verified.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B): dividends 16 % | 1.x dividendRate2026 |
| TVA | unchanged 21/11 % all year (B) | Y2026/Consumption.lean |
| CIT | unchanged (B) | |
| 1100 securities gains | annual assessment 16 %, Code art. 123 (1^2), Law 239/2025 XII(16), XIII(2)(b); intermediary regime not selected by disposal inputs | .replace |
| 1100 personal immovable sales | same ordinary-sale rates/base, both official year versions read | .same |
| 1100 immovable succession | ordinary liability both years;Code111(3),norm33(3),Code66;Law170/2026III temporaryextension only2026 | .replace |
| 4100 residential buildings | rate range unchanged; taxable value (input) table replaced (builder 5, B) | .same |
| high-value residential buildings/cars | read: 0.9% above statutory thresholds from1Jan2026 | Y2026/Property.lean |
| others | status by family | |
-/

namespace RoGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impozit pe profit" =>
    .same "TEDB CIT 2026: 16 % profit tax unchanged in the rate section (research ro.json, secondary, B)"
  | "5111 TVA (two rate periods)" => .replace RoGlobal.Y2026.Consumption.families
  | "5121 Accize armonizate (bere, vin, alcool, carburanți)" => .replace [RoGlobal.Y2026.Consumption.accF26]
  | "2200/3000 employer contributions" =>
    .same "a reviewer (Portal Legislativ, consolidated form 18.10.2026): art. 220^3 alin. (1) 2,25 %, no amendment note after 2017. (errata reviewer L ro 10, A)"
  | "5200 Impozitul pe mijloacele de transport (pass 11)" => .replace RoGlobal.Y2026.Other.families
  | "1100 Impozit pe câștigul din transferul titlurilor de valoare" =>
    .replace [{ name := "1100 Impozit pe câștigul din transferul titlurilor de valoare",
                covers := [], run := fun _ g _ => RoGlobal.Capital.p6cgCharges g 2026 }]
  | "1100 Impozit pe transferul proprietăților imobiliare" =>
    .same "Codul fiscal art.111(1),(4),(4^1)(a): ordinary personal ownership sales retain the same rates and minimum-value rule in2026; inheritance extensions are outside this family."
  | "1100 Impozit pe transferul proprietăților imobiliare prin moștenire" =>
    .replace [{ name := "1100 Impozit pe transferul proprietăților imobiliare prin moștenire", covers := [], run := fun _ g _ => RoGlobal.Capital.successionCharges g }]
  | "4100 Impozit pe clădiri rezidențiale (local rate input, framework pass)" =>
    .same "Codul fiscal art. 457 (1) 0,08-0,2 % unchanged in the consolidated form 18.10.2026 (Portal Legislativ); (1^1) rate not below the 2025 rate, (2) table replaced, (7)-(9) repealed (Legea 239/2025 art. XII pct. 27-29, from 1.1.2026), (6^1) age reductions (OUG 9/2026, from 27.2.2026) set the taxable value and the local rate, inputs here (builder 5, B)"
  | "1200 Impozit pe veniturile obținute din România de nerezidenți (pass 9)" =>
    .replace RoGlobal.Y2026.Wht.families
  | "4100 Impozitul special pe bunurile de valoare mare" => .replace [RoGlobal.Y2026.Property.hvF]
  | _ => .unknown

set_option linter.unusedVariables false in
/-- 2026 annual securities and ordinary residential-property input limitations. -/

def capProp26 (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity != .company && g.disposals.any (fun d => d.kind.isShares || d.kind == .bonds) then ["1100 2026: the ordinary annual-assessment regime applies at 16% to the supplied positive net securities gain (Codul fiscal art. 96, 119, 123 (1^2); Law 239/2025 XII(16), XIII(2)(b)). Assumptions: ordinary taxable disposals outside art. 96^1 intermediaries, no art. 93 exemption, no prior losses or foreign-country adjustments. These facts are not represented by disposal inputs. The separate art. 97 (8^1) intermediary regime is not computed by this family."] else [])
  ++ RoGlobal.Capital.immovableNotes g
  ++ RoGlobal.Capital.successionNotes g
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])
  ++ RoGlobal.Property.hvNotes g
  ++ RoGlobal.Property.residentialNotes g

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args (RoGlobal.Y2026.InterestCap.adjust c.raw)) "Codul fiscal art. 77-78 monthly wage deductions; HG 1506/2024 and HG 146/2026: minimum wage changes in July; OUG 89/2025 art. III: monthly wage relief changes in July. Dividends distributed from 2026 at 16%; remaining PIT limitations in unsupported.",
    families := familyYear,
    extra := [RoGlobal.Y2026.Req69InterestCap.family, RoGlobal.Y2026.Req87MonumentLandTax.family],
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (taxIds 497, 801, 806, 884, 3301, 494, 1301; none added or removed), so the 2025 heading-6000 reading carri ... (builder B13)" }, { oecd := .transactions, why := "\"There are no transfer taxes for companies for the transfer of property\"; only notary fees (PwC corporate other taxes 25.9.2026). (builder B13)" }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in Romania\" (PwC individual other taxes 25.9.2026). (builder B13)" }, { oecd := .estate, why := "\"No inheritance taxes apply in Romania, except in relation to transfer of real estate in certain circumstances. Gift taxes are not levied\" (PwC 25.9.2026). (builder B13)" }],
    notes := ["Romania 2026: kernel 2.10.0 dated model; family statuses in RoGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => RoGlobal.Consumption.unsupported args g ++ RoGlobal.Social.unsupported args g ++ RoGlobal.Y2026.Other.unsupported args g ++ capProp26 args g ++ RoGlobal.Y2026.Req69InterestCap.unsupported g ++ RoGlobal.Y2026.Req87MonumentLandTax.unsupported g }

def model : GlobalModel := RoGlobal.Cover.wrapModel 2026 (RoGlobal.model0.forYear plan)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (RoGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end RoGlobal.Y2026

namespace RoGlobal
open TaxKernel TaxKernel.Global

/-- Romania with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end RoGlobal
