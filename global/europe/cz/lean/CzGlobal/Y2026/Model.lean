import CzGlobal.Model
import CzGlobal.Y2026.Social
import CzGlobal.Y2026.SelfSocial
import CzGlobal.Y2026.SelfHealth
import CzGlobal.Y2026.PitLine
import CzGlobal.Y2026.Consumption
import CzGlobal.Y2026.Capital
import CzGlobal.Y2026.Monitor
import CzGlobal.FamilyIds

/-!
# Czechia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cz.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/cz_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | unknown (C): 23 % threshold 1 762 812 (TEDB, B) and the securities cap change researched; other 2026 amounts (slevy, employee max base) not: builder query | |
| DPH + excises | replaced: cigarettes § 104 (1) 2026 (2,39 Kč/kus, min 4,66), the rest kept (QA fix) | czechia-law, e-Sbírka |
| CIT, daň ze staveb, daň silniční | unchanged | |
| srážková daň | event-specific basis retained | zákon 586/1992 Sb., e-Sbírka, znění k 1. 7. 2026 |
| employer | changed (Y2026/Social.lean): max base 2 350 416 | § 21g |
| gains (stacked on PIT) | unknown | |
-/

namespace CzGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Daň z příjmů právnických osob" =>
    .same "ZDP § 21 odst. 1 (21 %) untouched by 360/2025 and 176/2025 (czechia-law diff read, A)"
  | "4100 Daň ze staveb (obytná budova, Praha 1) (local rate, gap pass)" =>
    .same "zákon 338/1992: last amendment 152/2025 (2025-10-01, czechia-law); Prague coefficients not re-read (B)"
  | "5200 Daň silniční (pass 10)" =>
    .same "zákon 16/1993: last amendment 218/2025 (2025-07-01, czechia-law); TEDB 2026 (B)"
  | "2200/3000 employer contributions" => .replace CzGlobal.Y2026.Social.families
  | "2300 self-employed social security premium" => .replace CzGlobal.Y2026.SelfSocial.families
  | "2300 self-employed public health premium" => .replace CzGlobal.Y2026.SelfHealth.families
  | "5111 DPH, 5121 spotřební daně" => .replace CzGlobal.Y2026.Consumption.families
  | "1200 Srážková daň (podíly na zisku, úroky a licenční poplatky)"
  | "1200 Srážková daň (služby) (pass 8)" => .same "zákon č. 586/1992 Sb., e-Sbírka, znění k 1. 7. 2026"
  | "1100 gains stacked on the 1.x income tax (pass 10)" => .replace CzGlobal.Y2026.Capital.families
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "ZDP 586/1992 § 16 / ZPSZ § 15a with průměrná mzda 2026 48 967 (NV 365/2025, ČSSZ, A): 23 % threshold 1 762 812, social ceiling 2 350 416; slevy 30 840 / 24 840, § 35c 15 204 / 22 320 / 27 840 unchanged (czechia-law HEAD, A); 1.x copy CzGlobal/Y2026/Pit (build/b2/cz_patch26.py, 6 guards); the original 1.x baseline used 2025 employee rates, přídavek and OSVČ minimum bases; dated updates follow; monitor M1 (2026-11-23): DPP participation limit (částka rozhodná, dohoda o provedení práce) 12000 (zákon 187/2006 § 7a odst. 1 (396/2025 Sb.)); minimální mzda 22 400 Kč měsíčně (sdělení 356/2025 Sb., bod 1; ZDP § 21g odst. 1; zákoník práce § 111; ZPVZP § 3); ZDP § 35c odst. 4: příjem podle § 6 nebo 7 alespoň ve výši šestinásobku minimální mzdy (134 400 Kč za rok 2026); OSVČ minimum monthly health base (50 % of průměrná mzda) 24484 (ZPVZP § 3a odst. 2, průměrná mzda 48967 (NV 365/2025 Sb.)); OSVČ minimum monthly assessment base, hlavní činnost 17139 (589/1992 Sb. § 14 (90/2026 Sb.)); OSVČ minimum monthly assessment base, vedlejší činnost 5387 (ZPSZ § 14 odst. 5 věta poslední, průměrná mzda 48967 (NV 365/2025 Sb.)); rozhodná částka for a vedlejší OSVČ (2,4 × VVZ × koeficient) 117521 (zákon 155/1995 § 10 odst. 2, průměrná mzda 48967 (NV 365/2025 Sb.)); maximální vyměřovací základ on the OSVČ path (48 × průměrná mzda) 2350416 (ZPSZ § 15a odst. 1, 6, průměrná mzda 48967 (NV 365/2025 Sb.))",
    families := familyYear,
    absent := [{ oecd := .transactions, why := "\"The real estate transfer tax was abolished in 2020\" (PwC corporate other taxes 27.7.2026). (builder B13)" }, { oecd := .estate, why := "\"There is no inheritance tax\"; gifts fall under PIT (PwC individual other taxes 27.7.2026). (builder B13)" }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in the Czech Republic\" (PwC 27.7.2026). (builder B13)" }],
    notes := ["Czechia 2026: kernel 2.10.0 dated model; family statuses in CzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => CzGlobal.Y2026.Consumption.unsupported args g ++ CzGlobal.Corporate.unsupported args g ++ CzGlobal.Capital.unsupported args g ++ CzGlobal.Y2026.Social.unsupported args g ++ CzGlobal.Y2026.SelfSocial.unsupported g ++ CzGlobal.Y2026.SelfHealth.unsupported g ++ CzGlobal.Property.unsupported args g ++ CzGlobal.Wealth.unsupported args g ++ CzGlobal.Other.unsupported args g ++ ["1100 PIT 2026: employee social and health rates and přídavek na dítě at 2025 values (not read for 2026: grade C, builder_query); the paušální režim and the životní minimum amounts at 2025 values; minimum wage, DPP limit and OSVČ minimum bases, rozhodná částka and maximum base are 2026 law (monitor M1, global/monitor)"] }

def model : GlobalModel := CzGlobal.Cover.wrapModel 2026 (CzGlobal.model0.forYear plan)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CzGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard CzGlobal.model0.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some CzGlobal.FamilyIds.fam22003000EmployerContributions)
#guard model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some CzGlobal.FamilyIds.fam22003000EmployerContributions)
end CzGlobal.Y2026

namespace CzGlobal
open TaxKernel TaxKernel.Global

/-- Czechia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CzGlobal
