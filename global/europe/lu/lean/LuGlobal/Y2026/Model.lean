import LuGlobal.Model
import LuGlobal.Y2026.Excise
import TaxKernel.Global2
import LuGlobal.Y2026.Social
import LuGlobal.Y2026.PitLine
import LuGlobal.Y2026.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead
import LuGlobal.Social
import LuGlobal.ChargeIds

/-!
# Luxembourg: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/lu.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/lu_cfg.json`.

| 2025 family | 2026 |
|---|---|
| TVA | unchanged (B) | filter |
| excise | C (changed, not separable) | |
| IRC | unchanged (B) | |
| PIT | C (barème identical per TEDB; indexed social amounts 2026 not read) | |
| others | unknown | |
-/

namespace LuGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((LuGlobal.model0.families.filter fun f => ["5111 Taxe sur la valeur ajoutée"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => (["Excise duty on"].any fun t => ch.tax.startsWith t) && !(LuGlobal.Y2026.Excise.names26.contains ch.tax)).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: carried forward, 2026 unverified"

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
      ((LuGlobal.model0.families.flatMap fun f => f.run a (carriedInput g) p).filter fun ch => ch.oecd == .excise && (ch.isId LuGlobal.ChargeIds.ExciseDutyOnEthylAlcohol || ch.isId LuGlobal.ChargeIds.ExciseDutyOnGasOilUsedAsHeatingFuelNonBu)).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impôt sur le revenu des collectivités" =>
    .same "LIR art. 174: IRC 16 % (14 % to 175 000); TEDB CIT LU situation 2026: rate section identical to 2025 (B)"
  | "5111 Taxe sur la valeur ajoutée" =>
    .replace (LuGlobal.Y2026.Excise.families ++ [carriedExcise])
  | "2200/3000 employer contributions" => .replace LuGlobal.Y2026.Social.families
  | "1200 Retenue à la source (revenus de capitaux) (pass 8)" =>
    .same "L.I.R. arts. 146, 148, 152 (15 % on dividends): none of the L.I.R.-amending laws of 1.7.2025-22.11.2026 touches them (Legilux SPARQL list and JO PDFs read; errata reviewer L2 lu 5, A)"
  | "5200 Taxe sur les véhicules routiers" => .same "loi modifiée du 22.12.2006 arts. 35-46 and RGD du 22.12.2006: Legilux SPARQL jolux:modifies lists no act amending the loi after 15.12.2020 or the RGD after 21.12.2012; the budget laws of 20.12.2024 and 19.12.2025 read, none touches them (research c2025/lu.json entry 6, A)"
  | "1100 gains stacked on the 1.x income tax (pass 10; art. 99ter / 100, pass 14; dated by the sale, one global rate, pass 17, kernel 2.7.0)" => .replace LuGlobal.Y2026.Capital.families
  | "4400 Droits d'enregistrement et de transcription (immeubles)" =>
    .same "sale of Luxembourg real estate: proportional registration duty incl. transcription 7 % (+3 % city surtax in Luxembourg City) (PwC corporate other taxes 31.7.2026) = 2025 model (7 %). (Reviewer R15; builder B13, B)"
  | "4300 Droits de succession (2025)" => .same "AED current2026 tariff; Loi1817 art24 exemption1250 and half-excess ceiling; Loi13juin1984 art10(2e), Loi1aout2001 art25 whole-share surcharge independently read26Nov2026"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "CCSS taux de cotisation 2026 (official table, y2026/research/src/lu/r1/ccss_params.html): pension 17 % (insured 8,5 %, self-employed 17 %; 2025: 16 %), soins 5,60 %, espèces 0,50 %, dépendance 1,40 % unchanged; maximum cotisable / SSM / nombre indice 13 518,68 / 2 703,74 / 968,04 from 1.1.2026 and 13 856,63 / 2 771,33 / 992,24 from 1.6.2026 (A); the amending law of CSS art. 238 not read; barème identical (TEDB PIT 2026, secondary) and no L.I.R.-amending law of 1.7.2025-22.11.2026 touches the barème or the credits (reviewer L2 screen: only art. 99bis al. 1a, 102 (6), 132 (3)); CIS/CIP/CII, CIM, CISSM amounts and the art. 272 allocation amounts carried from 2025 (B); CI-CO2 216 euros and coefficient 0,0054 from L.I.R. arts. 152ter(2), 154quater(2), 154quinquies(2), official ACD coordinated text 1.1.2026 updated 8.5.2026 (owners/LU/parameters_2026.json). 1.x copy LuGlobal/Y2026/Pit (build/bB3/lu_patch26.py; copy check diff=0 for 2022-2025 incl. --euromod, --eurostat); builder B3",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"Wealth taxes have been abolished from 1 January 2006 for individuals\" (PwC individual other taxes 3.8.2026). (builder B13)" }],
    notes := ["Luxembourg 2026: kernel 2.10.0 dated model; family statuses in LuGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => LuGlobal.Consumption.unsupported args g ++ droppedNotes args g ++ LuGlobal.Y2026.Social.unsupported args g ++ LuGlobal.Other.vrNotes [] g ++ LuGlobal.Y2026.Capital.unsupported26 args g ++ LuGlobal.Corporate.companyContributionNotes g }

def modelBase26 : GlobalModel := LuGlobal.Cover.wrapModel 2026 (LuGlobal.model0.forYear plan)

/-- Impôt foncier, the communal yearly tax on real property (2 Dec 2026). Administration des contributions directes
(impotsdirects.public.lu, read 2 Dec 2026): «L'impôt foncier est un impôt communal qui grève toutes les propriétés
immobilières bâties ou non bâties»; «base d'assiette = valeur unitaire x taux d'assiette»; «impôt foncier = base
d'assiette x taux communal» (loi modifiée du 1er décembre 1936 sur l'impôt foncier; the valeur unitaire is fixed by
the Service des évaluations immobilières on 1941 values). The taux d'assiette table of the 1936 law was not readable
(legilux serves a script page), so the base d'assiette itself is an input: the asset's `luBaseAssiette` (euros);
without it nothing is booked and the line is listed. The taux communal is the commune's: the asset's
`luTauxCommunal` (percent), and where it is absent the rate of the Ville de Luxembourg for «B4 maisons
unifamiliales et maisons de rapport», 250 % (vdl.lu, «Payer ses factures et impôts», read 2 Dec 2026). -/
def luAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def impotFoncier26 : Family :=
  { name := "4100 Impôt foncier (commune)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !a.kind.isRealEstate then none else
        let j := luAssetJson g i
        let base := TaxKernel.K.«luBaseAssiette».int j
        if base ≤ 0 then none else
        let t := TaxKernel.K.«luTauxCommunal».int j
        let taux := if t ≤ 0 then 250 else t
        some (flatCharge .propertyRecurrent "Impôt foncier (base d'assiette x taux communal)" (divR .down (base * taux) 100)
          (event := s!"asset {i + 1}") (level := .local) (base := base)
          (statute := "Loi modifiée du 1er décembre 1936 sur l'impôt foncier: base d'assiette (luBaseAssiette) x taux communal (luTauxCommunal; Ville de Luxembourg B4 250 % where absent)")) }

def impotFoncierNotes26 (g : CanonGlobal) : List String :=
  let js := (TaxKernel.K.«assets».arr g.raw).toList
  if (g.assets.zipIdx.any fun (a, i) => a.kind.isRealEstate && TaxKernel.K.«luBaseAssiette».int (js.getD i Lean.Json.null) ≤ 0) then
    ["4100 Impôt foncier: a property without luBaseAssiette (valeur unitaire x taux d'assiette, as on the commune's bulletin) is not computed"] else []

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [impotFoncier26],
    unsupported := fun args g => modelBase26.unsupported args g ++ impotFoncierNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LuGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on every contribution def and static contribution list of the model, picking a contribution by its typed id (`isContrib`) selects exactly the contributions its name did)
#guard [LuGlobal.Social.c0, LuGlobal.Social.c1, LuGlobal.Social.c2, LuGlobal.Social.c3, LuGlobal.Social.c4, LuGlobal.Y2026.Social.c0_26, LuGlobal.Y2026.Social.c1_26, LuGlobal.Y2026.Social.c2_26, LuGlobal.Y2026.Social.c3_26, LuGlobal.Y2026.Social.c4_26].all fun c => (c.name == LuGlobal.Social.c0.name) == c.isContrib LuGlobal.Social.c0
#guard (LuGlobal.Social.contribs.map (·.1)).all fun c => (c.name == LuGlobal.Social.c0.name) == c.isContrib LuGlobal.Social.c0
#guard (LuGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == LuGlobal.Social.c0.name) == c.isContrib LuGlobal.Social.c0
#guard LuGlobal.Social.c0.id.isSome
#guard [LuGlobal.Social.c0, LuGlobal.Social.c1, LuGlobal.Social.c2, LuGlobal.Social.c3, LuGlobal.Social.c4, LuGlobal.Y2026.Social.c0_26, LuGlobal.Y2026.Social.c1_26, LuGlobal.Y2026.Social.c2_26, LuGlobal.Y2026.Social.c3_26, LuGlobal.Y2026.Social.c4_26].all fun c => (c.name == LuGlobal.Social.c1.name) == c.isContrib LuGlobal.Social.c1
#guard (LuGlobal.Social.contribs.map (·.1)).all fun c => (c.name == LuGlobal.Social.c1.name) == c.isContrib LuGlobal.Social.c1
#guard (LuGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == LuGlobal.Social.c1.name) == c.isContrib LuGlobal.Social.c1
#guard LuGlobal.Social.c1.id.isSome
#guard [LuGlobal.Social.c0, LuGlobal.Social.c1, LuGlobal.Social.c2, LuGlobal.Social.c3, LuGlobal.Social.c4, LuGlobal.Y2026.Social.c0_26, LuGlobal.Y2026.Social.c1_26, LuGlobal.Y2026.Social.c2_26, LuGlobal.Y2026.Social.c3_26, LuGlobal.Y2026.Social.c4_26].all fun c => (c.name == LuGlobal.Social.c2.name) == c.isContrib LuGlobal.Social.c2
#guard (LuGlobal.Social.contribs.map (·.1)).all fun c => (c.name == LuGlobal.Social.c2.name) == c.isContrib LuGlobal.Social.c2
#guard (LuGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == LuGlobal.Social.c2.name) == c.isContrib LuGlobal.Social.c2
#guard LuGlobal.Social.c2.id.isSome
#guard [LuGlobal.Social.c0, LuGlobal.Social.c1, LuGlobal.Social.c2, LuGlobal.Social.c3, LuGlobal.Social.c4, LuGlobal.Y2026.Social.c0_26, LuGlobal.Y2026.Social.c1_26, LuGlobal.Y2026.Social.c2_26, LuGlobal.Y2026.Social.c3_26, LuGlobal.Y2026.Social.c4_26].all fun c => (c.name == LuGlobal.Social.c3.name) == c.isContrib LuGlobal.Social.c3
#guard (LuGlobal.Social.contribs.map (·.1)).all fun c => (c.name == LuGlobal.Social.c3.name) == c.isContrib LuGlobal.Social.c3
#guard (LuGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == LuGlobal.Social.c3.name) == c.isContrib LuGlobal.Social.c3
#guard LuGlobal.Social.c3.id.isSome
#guard [LuGlobal.Social.c0, LuGlobal.Social.c1, LuGlobal.Social.c2, LuGlobal.Social.c3, LuGlobal.Social.c4, LuGlobal.Y2026.Social.c0_26, LuGlobal.Y2026.Social.c1_26, LuGlobal.Y2026.Social.c2_26, LuGlobal.Y2026.Social.c3_26, LuGlobal.Y2026.Social.c4_26].all fun c => (c.name == LuGlobal.Social.c4.name) == c.isContrib LuGlobal.Social.c4
#guard (LuGlobal.Social.contribs.map (·.1)).all fun c => (c.name == LuGlobal.Social.c4.name) == c.isContrib LuGlobal.Social.c4
#guard (LuGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == LuGlobal.Social.c4.name) == c.isContrib LuGlobal.Social.c4
#guard LuGlobal.Social.c4.id.isSome
end LuGlobal.Y2026

namespace LuGlobal
open TaxKernel TaxKernel.Global

/-- Luxembourg with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end LuGlobal
