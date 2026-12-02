import FiGlobal.Model
import FiGlobal.Y2026.PitLine
import FiGlobal.Y2026.Consumption
import FiGlobal.Y2026.Social
import FiGlobal.Y2026.Wealth
import FiGlobal.Y2026.Other

/-!
# Finland: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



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
    .same "Tuloverolaki (1535/1992) 124 § at finland-law HEAD (laki/1992/1535/pykala-124.md, read): 'Yhteisön tuloveroprosentti on 20' as in 2025"
  | "1200 Lähdevero rajoitetusti verovelvolliselle (8)" =>
    .same "Lähdeverolaki (627/1978) 7 § at finland-law HEAD (laki/1978/627/pykala-007.md, read): 20 % / 30 % / 13 % items as in 2025"
  | "5111 Arvonlisävero" => .replace FiGlobal.Y2026.Consumption.families
  | "1100 Luovutusvoittovero (pääomatulo)" =>
    .same "TVL 124 § 2 mom. in the version in force 13.10.2026 (as amended by 873/2026): 30 % / 34 % above 30 000 EUR; 48 § 1 mom. 1 kohta unchanged (finland-law)"
  | "4400 Varainsiirtovero (kiinteistö)" =>
    .same "Varainsiirtoverolaki version in force 1.5.2026: 6 § 1 mom. 3 %, 20 § 1 mom. 1,5 %; 233/2026 and 288/2026 do not touch them (finland-law)"
  | "4100 Kiinteistövero (local rate input, framework pass)" =>
    .same "Kiinteistöverolaki version in force 1.8.2026: 12 § 0,41-1,00 % unchanged; 285/2026 and 723/2026 (11 § etc., first applied to tax year 2030) leave the 2026 bands (finland-law, B: only 12 § quoted)"
  | "2200/3000 employer contributions" => .replace FiGlobal.Y2026.Social.families
  | "4300 Perintövero (veroluokat I ja II)" => .replace [FiGlobal.Y2026.Wealth.perintFamily]
  | "4300 Lahjavero (veroluokat I ja II)" => .replace [FiGlobal.Y2026.Wealth.lahjaFamily]
  | "5200 Ajoneuvovero (käyttövoimavero)" => .replace FiGlobal.Y2026.Other.families
  | "5200 Autovero (uusi henkilöauto)" => .same "Autoverolaki 1482/1994 6 § and verotaulukko 1 A: unchanged for 2026"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Asteikkolaki 1140/2025; TVL as amended by 1141/2025 (106 §, 124 § 4 mom, 125 §: finland-law HEAD); VNA 1026/2025; ETK and Kela 2026 (RESEARCH_ERRATA fi pit); 1.x copy FiGlobal/Y2026/Pit (yp2026); Yle, 100 § reduction bands, lisavero rate, capital income tax at 2025 values, TyEL 53-62 single rate: B",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"There are no wealth taxes in Finland\" (PwC 24.6.2026)." }],
    notes := ["Finland 2026: kernel 2.10.0 dated model; family statuses in FiGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => FiGlobal.Y2026.Consumption.unsupported args g ++ FiGlobal.Corporate.unsupported args g ++ FiGlobal.Capital.unsupported args g ++ FiGlobal.Y2026.Social.unsupported args g ++ FiGlobal.Property.unsupported args g ++ FiGlobal.Y2026.Wealth.unsupported args g ++ FiGlobal.Y2026.Other.notes26 g }

def model : GlobalModel := FiGlobal.Cover.wrapModel 2026 (FiGlobal.model0.forYear plan)

#guard FiGlobal.model0.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end FiGlobal.Y2026

namespace FiGlobal
open TaxKernel TaxKernel.Global

/-- Finland with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end FiGlobal
