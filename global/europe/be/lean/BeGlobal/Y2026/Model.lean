import BeGlobal.Model
import BeGlobal.Y2026.Consumption
import BeGlobal.Y2026.PitLine
import BeGlobal.Y2026.Req42Portability
import BeGlobal.FamilyIds

/-!
# Belgium: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/be.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/be_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | unknown (C): brackets indexed (TEDB, B), quotité exemptée not read | |
| TVA + accises | unknown (C): hébergement 6 -> 12 % from 1.3.2026 needs a dated family; gasoil changed (B) | builder query |
| ISoc, précompte mobilier, ONSS employer | unchanged | TEDB / ONSS 2026/1 |
| plus-values 10 % (new 2026) | not modelled (C) | builder query |
| droits d'enregistrement | unknown | |
| 5111 TVA | changed (B, dated): logement/camping 12 % from 2026-03-01 (Y2026/Consumption.lean); excises dropped C | AR n° 20, TEDB 2026 |
| 1100 plus-values 10 % | new, not modelled (C) | loi du 6 avril 2026 |
-/

namespace BeGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def carriedRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j
def carriedInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := carriedRaw g.raw, household := { g.household with year := 2025, raw := carriedRaw g.household.raw } }
def carriedExcise : Family :=
  { name := "5121 carried forward entries", covers := [.excise],
    run := fun a g p =>
      ((BeGlobal.model.families.flatMap fun f => f.run a (carriedInput g) p).filter fun ch => ch.oecd == .excise).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impôt des sociétés" =>
    .same "TEDB CIT record 2026 (modified 2026-01-28): 25 % / PME 20 % as in 2025 (secondary, B; CIR 92 art. 215 not re-read)"
  | "1200 Précompte mobilier (pass 8)" =>
    .same "TEDB withholding record 2026: précompte mobilier 30 % (secondary, B; CIR 92 art. 269 not re-read)"
  | "2200/3000 employer contributions" =>
    .same "ONSS instructions 2026/1: cotisation patronale de base 19,88 % and modération salariale 4,27 % unchanged (A)"
  | "2300 principal independent contributions" =>
    .same "AR n°38 27.07.1967 art.12 §1; INASTI Cotisations 2026 pp.2-3: certified continuing principal minimum EUR890.42 per quarter (A)"
  | "2100 statutory pension health withholding" =>
    .same "Loi coordonnée 14.07.1994 art.191 al.1 7°: 3.55% on certified full-rate statutory old-age pension, in force income2025 and 2026; official Justel held SHA256 8b1c428d72952b6e6d5a962f630f6253edffe84f92c687e0d8e0341199e2fe62"
  | "5111 Taxe sur la valeur ajoutée" => .replace (BeGlobal.Y2026.Consumption.families ++ [carriedExcise])
  | "4400 Droits d'enregistrement (Région de Bruxelles-Capitale)" =>
    .same "PwC 10.9.2026 (individual and corporate other taxes): registration duty 12.5 % of the higher of price and fair market value in the Brussels and Walloon Regions (Flanders 12 %, 2 % on a sole home); the 2026 developments listed are Flemish (regularisation scheme) and the federal capital-gains tax, ... (Reviewer R19; builder B17, B)"
  | "4100 Précompte immobilier (Bruxelles)" =>
    .same "Bruxelles Fiscalité 2026 (be.brussels, read 1.12.2026): index 2,3; 1,25 % + 989 agglomeration centimes; Ville de Bruxelles 3 457 centimes (bruxelles.be); prime Be.Home EUR 164 (A)"
  | "4300 Schenkbelasting (Vlaanderen2025)" => .same "VCF arts2.8.1.0.1,2.8.3.0.1,2.8.4.1.1(2), official version valid31Dec2026 fetched26Nov2026: registered ordinary movable gifts, 3% direct line/partners and7% others; supplied statutory value"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Income year 2026 (AI 2027): SPF Finances 'Taux d imposition' (official, A): art. 130 tranches 16.720 / 29.510 / 51.070, quotité exemptée 11.550 (loi du 15.7.2026 base 4.945); official SPF AI2027 publication3August2026 (042cb526,SHA68e221): art13411.750/16.720/27.860/51.070, art1331290/19.720/24.990/4.200; art132child1/2:2130/5130; quotient11780ordinary/12790bothspouses66atJanuary1assessment; forfait6070; original words/years/conditions and owner parameter-input generator in HOUSEHOLD_2026_SOURCE_PARAMETERS.json; country parameter patch BeGlobal/Y2026/Pit (original build/b2/be_patch26.py; owner tools/onss26_generator.py); ONSS social bonus from published2026 dated tables (L20December1999 art2; RD17January2000 art1; source hashes and conditions owners/BE/ONSS_2026_SOURCE_PARAMETERS.json), ordinary nonmanual employee/twelve equal months/full service; fiscal bonus CIR92art289ter/1, AI2027 indexed maximum, sources owners/BE/SOURCES.md; Brussels family allowances, City of Brussels rate and dividend exemption carried2025 (C, flagged)",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (none added or removed), so the 2025 heading-6000 reading (and its grade) carries over; not modelled. (builder B13)" }],
    notes := ["Belgium 2026: kernel 2.10.0 dated model; family statuses in BeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BeGlobal.Y2026.Consumption.unsupported args g ++ BeGlobal.Corporate.unsupported args g ++ (if ordinaryListedGainReady g then [] else BeGlobal.Capital.unsupported args g) ++ BeGlobal.Social.unsupported args g ++ BeGlobal.Property.unsupported args g ++ BeGlobal.Wealth.unsupported args g ++ BeGlobal.Other.unsupported args g ++ (if ordinaryListedGainReady g then ["1100 ordinary listed-share financial gain: CIR92 arts90(9)(c),96/2,102,171(2)(e),466; income2026 single resident, one post-2025-acquired and 2026-sold listed holding below substantial-participation threshold, no other income or disposal; federal 10% after indexed EUR10000 annual allowance, excluded from municipal surcharge; no other financial-asset profiles computed"] else if g.household.capitalGains != 0 && ordinaryFinancialGainReady g.household then ["1100 ordinary financial securities gains: conditional income2026 separate assessment after indexed EUR10000 annual allowance; class/net basis/assessment facts confirmed by caller; other profiles and payment timelines not computed"] else ["1100 impôt sur les plus-values sur actifs financiers (10 %, loi du 6 avril 2026, from 2026-01-01): not modelled (grade C: the gain over the 31.12.2025 reference value, the 10 000 EUR exemption and its carry-forward, losses and substantial-holding rules are not in the research)"]) ++ flemishPortabilityUnsupported g }

def model : GlobalModel :=
  { BeGlobal.model.forYear plan with
    families := (BeGlobal.model.forYear plan).families ++ [ordinaryListedGainFamily, longTermSavingsTaxFamily, flemishPortabilityFamily] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard BeGlobal.model.families.all fun f => (f.name == "1100 2026 ordinary listed-share financial gain") == (f.id == some BeGlobal.FamilyIds.fam11002026OrdinaryListedShareFinancialG)
#guard model.families.all fun f => (f.name == "1100 2026 ordinary listed-share financial gain") == (f.id == some BeGlobal.FamilyIds.fam11002026OrdinaryListedShareFinancialG)
end BeGlobal.Y2026

namespace BeGlobal
open TaxKernel TaxKernel.Global

/-- Belgium with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BeGlobal
