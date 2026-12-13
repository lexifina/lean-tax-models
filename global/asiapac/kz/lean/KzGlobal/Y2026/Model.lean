import KzGlobal.Model
import KzGlobal.Y2026.Capital
import KzGlobal.Y2026.Consumption
import KzGlobal.Y2026.Pit
import KzGlobal.Y2026.Social
import KzGlobal.Y2026.Subsoil
import KzGlobal.Y2026.SinglePayment
import KzGlobal.Y2026.Req36Prop592
import KzGlobal.Y2026.Req37Land579
import KzGlobal.Y2026.Req38Veh830
import KzGlobal.Y2026.Req48Ukm538
import KzGlobal.Y2026.Req60Osms820
import KzGlobal.Y2026.Req67CondoLand583
import KzGlobal.Y2026.Req68Div370
import KzGlobal.Y2026.Req71Env640
import KzGlobal.Y2026.Req83Env639
import KzGlobal.Y2026.Req93Env639Water
import KzGlobal.Y2026.Req98Map232
import KzGlobal.Y2026.Req99Met781
import KzGlobal.Y2026.Req100Env639Cat23
import KzGlobal.FamilyIds

/-!
# Kazakhstan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/kz.json` (new Tax Code of 18 July 2025 No. 214-VIII, in force 2026-01-01). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/kz_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (grade C): standard deduction and МРП 2026 not read |
| 5111 НДС, 5121 акцизы | changed: 16 %, medicines 5 %; business VAT and excises C |
| 1200 corporate | changed family: КПН 20 % kept; 25 % list and withholding C |
| all other families | unknown (grade C) |
| PIT (1.x) | changed (builder 3): Tax Code 2025 art. 363, 403; MRP 4 325 (B: OPV/VOSMS, dividend exemptions not read) | `Y2026.Pit` |
| 1100 dividends | changed: 5 % to 230 000 МРП (994 750 000), 15 % above | `Y2026.Capital` |
| 5121 акцизы | changed (builder 6, a reviewer kz 2): ст. 537 п. 6 spirits 2 805, wine 38, beer 99, filter cigarettes 18 051 per 1000 | `Y2026.Consumption` |
| 1200 withholding | changed (builder 6, a reviewer kz 4): ст. 682 п. 1 interest 10 %, dividends to >= 25 % holders 5 % to 230 000 МРП | `Y2026.Consumption` |
| 2200 employer contributions | changed (builder 6, a reviewer kz 11): ОПВР 3.5 % (Social Code art. 251), СО and ОСМС unchanged | `Y2026.Social` |
| 1200, 4100, 5111, 5120, 5121, 5200 additions | 30 Nov 2026: oil MET (ст. 778 п. 1 подп. 1)), excess profit tax (ст. 800-808), ст. 337 п. 2 подп. 13), PE net-income tax (ст. 689), bulk wine (ст. 537 п. 6 стр. 10-11), environmental fee (ст. 639-640), foreign e-commerce VAT (ст. 826-827), legal persons' property and land tax (ст. 590-592, 577-579, 582-583), on their inputs only | `Y2026.Subsoil` |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace KzGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 НДС, 5121 акцизы" => .replace Subsoil.consFamilies
  | "1200 corporate income tax and withholding" => .replace Subsoil.corpFamilies
  | "1100 capital income (final/schedular)" => .replace KzGlobal.Y2026.capitalFamilies26
  | "2200 employer social contributions" => .replace [SinglePayment.social26]
  | "3000 social tax" => .replace [KzGlobal.Y2026.Social.socTaxF26]
  | "4100 recurrent taxes on immovable property" =>
    .same "Tax Code of 18.07.2025 No. 214-VIII (in force 1.1.2026) art. 602 (1): the same 16-band schedule as Tax Code 2017 art. 531 (1) (0.05 % to 2 m ... 0.75 % to 450 m, 2 946 600 + 2 % above 450 m) (old.adilet text, workB/fetch/kz/tc2025.html.txt; reviewer M, A)"
  | "5123 customs import duty (WTO IDB 2025)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    extra := (Subsoil.extra.filter (fun f => (f.id != some KzGlobal.FamilyIds.fam410020262) && (f.id != some KzGlobal.FamilyIds.fam41002026) && (f.id != some KzGlobal.FamilyIds.fam52002026))) ++ [Req36Prop592.family, Req37Land579.family, Req38Veh830.family, Req48Ukm538.family, Req60Osms820.family, Req67CondoLand583.family, Req68Div370.family, Req71Env640.family, Req83Env639.family, Req93Env639Water.family, Req98Map232.family, Req99Met781.family, Req100Env639Cat23.family, SinglePayment.family],
    absent := [{ oecd := .wealth, why := "Not levied in 2026: not levied in 2026: Tax Code of 18 July 2025 No. 214-VIII (in force 1 Jan 2026; old.adilet.zan.kz text, workB/fetch/kz/tc2025.html.txt) art. 201 lists every tax: corporate and individual income tax, VAT, excise, rent tax on exports, subsoil taxes, social tax,  (reviewer D2, A)" },
               { oecd := .estate, why := "Not levied in 2026: not levied in 2026: Tax Code of 18 July 2025 No. 214-VIII (in force 1 Jan 2026; old.adilet.zan.kz text, workB/fetch/kz/tc2025.html.txt) art. 201 lists every tax: corporate and individual income tax, VAT, excise, rent tax on exports, subsoil taxes, social tax,  (reviewer D2, A)" },
               { oecd := .transactions, why := "Taxes on property transfers: not levied in 2026: Налоговый кодекс РК (2025) ст. 22 п. 2 and ст. 201 п. 1 (taxes: CIT, PIT, VAT, excise, export rent tax, subsoil-user taxes, social, vehicle, land, property, gambling business). The state duty for notarising contracts alienating real estate or vehicles (Tax Code 2025 art. 667 (1) 1)-3), e.g. \"другим лицам – 7 МРП;\") and the registration fees (art. 615 (1): \"Ставки регистрационных сборов определяются в размере, кратном месячному расчетному показателю (далее по тексту настоящей главы – МРП)\") are fixed amounts in MRP per act, not set by the transaction value (one step at a value of 30 MRP): charges for a service, not taxes in the OECD sense (a fee is a tax only when clearly out of proportion to the service), so heading 4400 holds no tax (old.adilet.zan.kz text, workB/fetch/kz/tc2025.html.txt; builder 6, A)" }],
    notes := ["Kazakhstan 2026: kernel 2.10.0 dated model; family statuses in KzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => Consumption.unsupported args g ++ KzGlobal.Y2026.Social.notes26 g ++ ((Subsoil.unsupported g).filter (fun s => !s.startsWith "4100 налог на имущество:" && !s.startsWith "4100 земельный налог:")) ++ Req36Prop592.unsupported g ++ Req37Land579.unsupported g ++ Req38Veh830.unsupported g ++ Req48Ukm538.unsupported g ++ Req60Osms820.unsupported g ++ Req67CondoLand583.unsupported g ++ Req68Div370.unsupported g ++ Req71Env640.unsupported g ++ Req83Env639.unsupported g ++ Req93Env639Water.unsupported g ++ Req98Map232.unsupported g ++ Req99Met781.unsupported g ++ Req100Env639Cat23.unsupported g ++ SinglePayment.unsupported g }

def model : GlobalModel :=
  { KzGlobal.model.forYear plan with
    inputNotes := fun g => (KzGlobal.model.forYear plan).inputNotes g ++ KzGlobal.Y2026.Req99Met781.mineralNotes g }  -- L057 (reviewer D15): mineral texts read as no row, reported

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026
#guard plan.absent.length == 3

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duty (WTO IDB 2025)"].all fun n => (KzGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard KzGlobal.model.families.all fun f => (f.name == "4100 земельный налог юридических лиц (2026)") == (f.id == some KzGlobal.FamilyIds.fam41002026)
#guard model.families.all fun f => (f.name == "4100 земельный налог юридических лиц (2026)") == (f.id == some KzGlobal.FamilyIds.fam41002026)
#guard KzGlobal.model.families.all fun f => (f.name == "4100 налог на имущество юридических лиц (2026)") == (f.id == some KzGlobal.FamilyIds.fam410020262)
#guard model.families.all fun f => (f.name == "4100 налог на имущество юридических лиц (2026)") == (f.id == some KzGlobal.FamilyIds.fam410020262)
#guard KzGlobal.model.families.all fun f => (f.name == "5200 плата за негативное воздействие на окружающую среду (2026)") == (f.id == some KzGlobal.FamilyIds.fam52002026)
#guard model.families.all fun f => (f.name == "5200 плата за негативное воздействие на окружающую среду (2026)") == (f.id == some KzGlobal.FamilyIds.fam52002026)
end KzGlobal.Y2026

namespace KzGlobal
open TaxKernel TaxKernel.Global

/-- Kazakhstan with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end KzGlobal
