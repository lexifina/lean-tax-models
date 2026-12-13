import FiGlobal.Model
import FiGlobal.Y2026.PitLine
import FiGlobal.Y2026.Consumption
import FiGlobal.Y2026.Social
import FiGlobal.Y2026.Wealth
import FiGlobal.Y2026.Other
import FiGlobal.Social
import FiGlobal.Y2026.Pit.Assess
import FiGlobal.FamilyIds

/-!
# Finland: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/fi.json` (finland-law AVL 2026) and finland-law HEAD texts read by builder 2. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/fi_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5111 ALV | changed (Y2026/Consumption.lean): 85 § 13,5 %; excises dropped C | AVL 84, 85, 85 a § at HEAD |
| 1200 CIT, lähdevero | unchanged | TVL 124 §, LähdeVL 7 § at HEAD |
| others | unknown | |
| PIT | changed (1.x copy, yp2026): scale 1140/2025, 125 § work credit, 100 §/124 §, contributions 2026 | finland-law |
-/

namespace FiGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Yhteisön tulovero" =>
    .same "Tuloverolaki (1535/1992) 124 § at finland-law HEAD (laki/1992/1535/pykala-124.md, read by builder 2): 'Yhteisön tuloveroprosentti on 20' as in 2025 (A)"
  | "1200 Lähdevero rajoitetusti verovelvolliselle (pass 8)" =>
    .same "Lähdeverolaki (627/1978) 7 § at finland-law HEAD (laki/1978/627/pykala-007.md, read by builder 2): 20 % / 30 % / 13 % items as in 2025 (A)"
  | "5111 Arvonlisävero" => .replace FiGlobal.Y2026.Consumption.families
  | "1100 Luovutusvoittovero (pääomatulo)" =>
    .same "TVL 124 § 2 mom. in the version in force 13.10.2026 (as amended by 873/2026): 30 % / 34 % above 30 000 EUR; 48 § 1 mom. 1 kohta unchanged (finland-law, errata reviewer L fi 0, A)"
  | "4400 Varainsiirtovero (kiinteistö)" =>
    .same "Varainsiirtoverolaki version in force 1.5.2026: 6 § 1 mom. 3 %, 20 § 1 mom. 1,5 %; 233/2026 and 288/2026 do not touch them (finland-law, errata reviewer L fi 9, A)"
  | "4100 Kiinteistövero (local rate input, framework pass)" =>
    .same "Kiinteistöverolaki version in force 1.8.2026: 12 § 0,41-1,00 % unchanged; 285/2026 and 723/2026 (11 § etc., first applied to tax year 2030) leave the 2026 bands (finland-law, errata reviewer L fi 10; B: only 12 § quoted)"
  | "2200/3000 employer contributions" => .replace FiGlobal.Y2026.Social.families
  | "4300 Perintövero (veroluokat I ja II)" => .replace [FiGlobal.Y2026.Wealth.perintFamily]
  | "4300 Lahjavero (veroluokat I ja II)" => .replace [FiGlobal.Y2026.Wealth.lahjaFamily]
  | "5200 Ajoneuvovero (käyttövoimavero)" => .replace FiGlobal.Y2026.Other.families
  | "5200 Autovero (uusi henkilöauto)" => .same "Autoverolaki 1482/1994 6 § and verotaulukko 1 A: unchanged for 2026"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Asteikkolaki 1140/2025; TVL as amended by 1141/2025 (106 §, 124 § 4 mom, 125 §: finland-law HEAD); VNA 1026/2025; ETK and Kela 2026 (RESEARCH_ERRATA fi pit, A); 1.x copy FiGlobal/Y2026/Pit (yp2026, build/b2/fi_patch26.py); Yle, 100 § reduction bands, lisavero rate, capital income tax at 2025 values, TyEL 53-62 single rate: B",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"There are no wealth taxes in Finland\" (PwC 24.6.2026). (builder B13)" }],
    notes := ["Finland 2026: kernel 2.10.0 dated model; family statuses in FiGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => FiGlobal.Y2026.Consumption.unsupported args g ++ FiGlobal.Corporate.unsupported args g ++ FiGlobal.Capital.unsupported args g ++ FiGlobal.Y2026.Social.unsupported args g ++ FiGlobal.Property.unsupported args g ++ FiGlobal.Y2026.Wealth.unsupported args g ++ FiGlobal.Y2026.Other.notes26 g }

def model : GlobalModel := FiGlobal.Cover.wrapModel 2026 (FiGlobal.model0.forYear plan)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard FiGlobal.model0.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on every contribution def and static contribution list of the model, picking a contribution by its typed id (`isContrib`) selects exactly the contributions its name did)
#guard [FiGlobal.Social.c0, FiGlobal.Social.c1, FiGlobal.Social.c2, FiGlobal.Y2026.Social.c0_26, FiGlobal.Y2026.Social.c1_26, FiGlobal.Y2026.Social.c2_26, FiTax26.dailyContribution].all fun c => (c.name == FiGlobal.Social.c0.name) == c.isContrib FiGlobal.Social.c0
#guard (FiGlobal.Social.contribs.map (·.1)).all fun c => (c.name == FiGlobal.Social.c0.name) == c.isContrib FiGlobal.Social.c0
#guard (FiGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == FiGlobal.Social.c0.name) == c.isContrib FiGlobal.Social.c0
#guard FiGlobal.Social.c0.id.isSome
#guard [FiGlobal.Social.c0, FiGlobal.Social.c1, FiGlobal.Social.c2, FiGlobal.Y2026.Social.c0_26, FiGlobal.Y2026.Social.c1_26, FiGlobal.Y2026.Social.c2_26, FiTax26.dailyContribution].all fun c => (c.name == FiGlobal.Social.c1.name) == c.isContrib FiGlobal.Social.c1
#guard (FiGlobal.Social.contribs.map (·.1)).all fun c => (c.name == FiGlobal.Social.c1.name) == c.isContrib FiGlobal.Social.c1
#guard (FiGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == FiGlobal.Social.c1.name) == c.isContrib FiGlobal.Social.c1
#guard FiGlobal.Social.c1.id.isSome
#guard [FiGlobal.Social.c0, FiGlobal.Social.c1, FiGlobal.Social.c2, FiGlobal.Y2026.Social.c0_26, FiGlobal.Y2026.Social.c1_26, FiGlobal.Y2026.Social.c2_26, FiTax26.dailyContribution].all fun c => (c.name == FiGlobal.Social.c2.name) == c.isContrib FiGlobal.Social.c2
#guard (FiGlobal.Social.contribs.map (·.1)).all fun c => (c.name == FiGlobal.Social.c2.name) == c.isContrib FiGlobal.Social.c2
#guard (FiGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == FiGlobal.Social.c2.name) == c.isContrib FiGlobal.Social.c2
#guard FiGlobal.Social.c2.id.isSome
#guard [FiGlobal.Social.c0, FiGlobal.Social.c1, FiGlobal.Social.c2, FiGlobal.Y2026.Social.c0_26, FiGlobal.Y2026.Social.c1_26, FiGlobal.Y2026.Social.c2_26, FiTax26.dailyContribution].all fun c => (c.name == FiGlobal.Y2026.Social.c0_26.name) == c.isContrib FiGlobal.Y2026.Social.c0_26
#guard (FiGlobal.Social.contribs.map (·.1)).all fun c => (c.name == FiGlobal.Y2026.Social.c0_26.name) == c.isContrib FiGlobal.Y2026.Social.c0_26
#guard (FiGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == FiGlobal.Y2026.Social.c0_26.name) == c.isContrib FiGlobal.Y2026.Social.c0_26
#guard FiGlobal.Y2026.Social.c0_26.id.isSome
#guard [FiGlobal.Social.c0, FiGlobal.Social.c1, FiGlobal.Social.c2, FiGlobal.Y2026.Social.c0_26, FiGlobal.Y2026.Social.c1_26, FiGlobal.Y2026.Social.c2_26, FiTax26.dailyContribution].all fun c => (c.name == FiGlobal.Y2026.Social.c1_26.name) == c.isContrib FiGlobal.Y2026.Social.c1_26
#guard (FiGlobal.Social.contribs.map (·.1)).all fun c => (c.name == FiGlobal.Y2026.Social.c1_26.name) == c.isContrib FiGlobal.Y2026.Social.c1_26
#guard (FiGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == FiGlobal.Y2026.Social.c1_26.name) == c.isContrib FiGlobal.Y2026.Social.c1_26
#guard FiGlobal.Y2026.Social.c1_26.id.isSome
#guard [FiGlobal.Social.c0, FiGlobal.Social.c1, FiGlobal.Social.c2, FiGlobal.Y2026.Social.c0_26, FiGlobal.Y2026.Social.c1_26, FiGlobal.Y2026.Social.c2_26, FiTax26.dailyContribution].all fun c => (c.name == FiGlobal.Y2026.Social.c2_26.name) == c.isContrib FiGlobal.Y2026.Social.c2_26
#guard (FiGlobal.Social.contribs.map (·.1)).all fun c => (c.name == FiGlobal.Y2026.Social.c2_26.name) == c.isContrib FiGlobal.Y2026.Social.c2_26
#guard (FiGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == FiGlobal.Y2026.Social.c2_26.name) == c.isContrib FiGlobal.Y2026.Social.c2_26
#guard FiGlobal.Y2026.Social.c2_26.id.isSome
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard FiGlobal.model0.families.all fun f => (f.name == "1100 Luovutusvoittovero (pääomatulo)") == (f.id == some FiGlobal.FamilyIds.fam1100LuovutusvoittoveroPaaomatulo)
#guard model.families.all fun f => (f.name == "1100 Luovutusvoittovero (pääomatulo)") == (f.id == some FiGlobal.FamilyIds.fam1100LuovutusvoittoveroPaaomatulo)
end FiGlobal.Y2026

namespace FiGlobal
open TaxKernel TaxKernel.Global

/-- Finland with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end FiGlobal
