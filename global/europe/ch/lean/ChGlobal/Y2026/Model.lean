import ChGlobal.Model
import ChGlobal.Y2026.Corporate
import ChGlobal.Y2026.Wealth
import ChGlobal.Y2026.PitLine
import ChGlobal.Y2026.Cantons
import ChGlobal.Y2026.Req44PrivateInterestCap
import ChGlobal.Y2026.Req89VsWealth
import ChGlobal.Y2026.Req90NwPit
import ChGlobal.Y2026.Req95GlPit
import TaxKernel.Keys
import TaxKernel.KeyRead
import ChGlobal.Social
import ChGlobal.FamilyIds

/-!
# Switzerland: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ch.json` (switzerland-law current to 2026-10-01; ESTV calculator 2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ch_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B) | DBG Art. 36 (1) single 2026; ZH § 35, § 34, § 31 (2), Kanton 95 %; DBG married 2026 (top-up); City Steuerfuss 119% confirmed2026; BVG2026 monetary limits confirmed; pension-plan conditions open |
| MWST + excises, private gains, VSt, AHV/ALV | unchanged (A) | switzerland-law versions |
| 1200 Gewinnsteuer | changed (B): Steuerfuss Kanton 95 % | Y2026/Corporate.lean |
| 4200 | Kapitalsteuer at 95 % (B); Vermögenssteuer § 47 2026 tariff (VO kalte Progression, A) at 95 % / 119 % | Y2026/Wealth.lean |
| 4300, 5200 | unknown | |
-/

namespace ChGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- OfficialAHV/IVleaflet2.02,stand1Jan2026,sections3-9: ordinaryfull-year
insuredself-employment10%, reducedscale5371..9321per100000below60500,
minimum530below10100, ancillary2500andminimum-employmentproofconditions.
Theexisting2025income/addback/CHF100rounding andage18..63restrictionare
retained; partialyears/reference-age/roundingdetails carried forward, 2026 unverified. -/
def selfFamily26 : Family :=
  { ChGlobal.Social.selfFamily2025 with
    run := fun args g prev =>
      (ChGlobal.Social.selfFamily2025.run args { g with year := 2025 } prev).map fun ch =>
        { ch with statute := ch.statute ++ "; OfficialAHV/IVleaflet2.02stand1Jan2026sections3-9read:combined2026scale/minimum/ancillaryproofandnetaddback; remainingrounding/partialperiod/reference-ageassumptions carried forward, 2026 unverified" } }

set_option linter.unusedVariables false in
/-- A transfer that names its canton as `region` (and no `taxCanton`) is taxed by that canton, as one naming
`taxCanton`: the cantonal inheritance and gift rules (ZH, ZG, BS, SG and the others) read `taxCanton` (3 Dec 2026). -/
def taxCantonFromRegion (g : CanonGlobal) : CanonGlobal :=
  match g.raw.getObjValD TaxKernel.K.«transfers».name with
  | .arr a =>
    if !(a.any fun j => TaxKernel.K.«region».str j != "" && TaxKernel.K.«taxCanton».str j == "") then g else
    let a' := a.map fun j => if TaxKernel.K.«region».str j != "" && TaxKernel.K.«taxCanton».str j == "" then j.setObjValAs! "taxCanton" (TaxKernel.K.«region».str j).toUpper else j
    { g with raw := g.raw.setObjVal! TaxKernel.K.«transfers».name (Lean.Json.arr a') }
  | _ => g

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 MWST, 5121 MinöSt TSt AlkSt" =>
    .same "switzerland-law (current to 2026-10-01): no MWSTG or TStG version after the one in force on 2025-07-01 (MWSTG Art. 25 8.1/2.6/3.8 %); MinöStG 2026-01-01 version changes only Art. 18 (Art. 12, Anhang 1 unchanged); AlkG and BStG unchanged (research ch.json entries 1-5, A)"
  | "5121 Biersteuer" =>
    .same "BStG (SR 641.411) Art. 11: the 2023-09-01 consolidation (AS 2022 491) is the last BStG version in switzerland-law (current to 2026-10-01), so Fr. 16.88 / 25.32 / 33.76 per hl hold in 2026 (research I c2025/ch.json entry 5, A)"
  | "1100 private Kapitalgewinne (steuerfrei)" =>
    .same "DBG Art. 16 (3) (private capital gains exempt) not touched by the 2026-01-01 or 2026-09-02 DBG versions in switzerland-law (A)"
  | "1200 Verrechnungssteuer (royalties, services) (pass 8)" =>
    .same "switzerland-law: no VStG version after the one in force on 2025-07-01; Art. 4 (1) unchanged (A)"
  | "2100 AHV/IV/EO non-employed" =>
    .same "AHVG3/10; official2025notice1.2025section3 and2026leaflet2.03sections3..8 independently read: minimum530 and same wealth/pension scale, spouse/minimum-category conditions"
  | "2300 AHV/IV/EO self-employed" => .replace [selfFamily26]
  | "2200/3000 employer contributions" =>
    .same "AHV/IV official leaflet 2.01 (1 January 2026), paragraph 3: employer AHV/IV/EO 5.3 %; BSV historical rates unchanged since 2021 (AHVG Art. 13, IVG Art. 3, EOG Art. 27); AVIG 2026-01-01 version does not touch Art. 3 or 4; UVV Art. 22 ceiling 148 200 unchanged (A)"
  | "1200 direkte Bundessteuer, Verrechnungssteuer, Gewinnsteuer Kanton/Stadt Zürich" => .replace ChGlobal.Y2026.Corporate.families
  | "4200 Vermögenssteuer, Kapitalsteuer (Kanton, Stadt Zürich)" => .replace ChGlobal.Y2026.Wealth.families
  | "4300 Erbschafts- und Schenkungssteuer (Kanton Zürich)" => .replace ((ChGlobal.Wealth.families.filter (fun f => f.id == some ChGlobal.FamilyIds.fam4300ErbschaftsUndSchenkungssteuerKant)).map fun f => { f with run := fun args g0 prev => let g := taxCantonFromRegion g0; (f.run args g prev).map fun ch => if ch.statute == "ESchG ZH §§ 11, 21, 22, 23" then ch.citeYear 2026 "ZH-Lex version list of LS 632.1 read on 2026-11-23 (zh.ch Gesetzessammlung): Nachtrag 071 is still \"aktuell\" (in force since 1.1.2011), as in the 2024-2025 captures the model cites; no later Nachtrag, so ESchG §§ 11, 21-23 are the text the 2025 model read. (Reviewer R1; builder B1, A)" else ch })
  | "5200 Verkehrsabgabe (Kanton Zürich) (pass 13)" =>
    .same "ZH-Lex 2026-11-23: Verkehrsabgabengesetz LS 741.1 is still Nachtrag 103 (the 2025 tariff page linked the same); the Verkehrsabgabenverordnung LS 741.11 has Nachtrag 131 in force 1.1.2026 (099 until then): its new footnotes 17-19 (RRB 5.3.2025, OS 80, 126) touch only §§ 3, 3a, 3b (assignment, auc ... (Reviewer R1; builder B1, B)"
  | "4400 Eidgenössische Umsatzabgabe (reviewer K3)" => .same "switzerland-law: no StG (SR 641.10) version dated after the one in force on 2025-07-01 (repo current to 2026-10-01; commit subjects read 2024-06..2026-10). Umsatzabgabe Art. 13-16 unchanged. | NEEDS25 (reviewer R22): Eidgenoessische Umsatzabgabe read (StG Art. 13, 16, 17, switzerland-law HEAD; same text in force all of 2025 and 2026): a transfer for consideration of taxable securities where a party or intermediary is a securities dealer bears 1.5 per mille of the consideration for securities issued by a Swiss resident and 3 per mille for foreign ones; the dealer owes half a duty for itself (when a party) and for each party that is neither a registered dealer nor an exempt investor, so an individual buyer or seller bears 0.75 / 1.5 per mille. Input: disposals[].proceeds of shares and bonds (sales); purchases are not an input, and whether a Swiss dealer is involved is assumed (no input). (reviewer K3)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "DBG Art. 36 (1) 2026 limits (AS 2025 579, A; bases derived by the table rule, B); StG ZH § 35 tariffs 2026, § 34 Kinderabzug 9 400, § 31 (2) 6 200, Steuerfuss Kanton 95 % (VO kalte Progression ab 1.1.2026, A); 1.x copy ChGlobal/Y2026/Pit (fed2026); DBG Art. 36 (2) married tariff 2026 (switzerland-law 642.11/art-036.md HEAD, A; build/b2/ch_patch26_married.py), Elternabzug 263 unchanged; City of Zürich Steuerfuss 119% for2026 (GR2025/391, council decision 11December2025, Ziffer3); BVG2026 monetary limits confirmed (BVG Arts.7-9; AHV/IV-BSV-SECO January2026); contribution allocation and eligibility not verified, so B",
    families := familyYear,
    extra := [ChGlobal.Y2026.Cantons.family, ChGlobal.Y2026.Req44PrivateInterestCap.family, ChGlobal.Y2026.Cantons.lumpSumFamily, ChGlobal.Y2026.Req89VsWealth.family, ChGlobal.Y2026.Req90NwPit.family, ChGlobal.Y2026.Req95GlPit.family],
    absent := [{ oecd := .propertyRecurrent, why := "4100: no recurrent property tax in the canton and city of Zürich in 2026: StG ZH Nachtrag 132 (Stand 1.4.2026) § 1, § 205 unchanged (reviewer R19, A) (reviewer G1)" }],  -- L033 (reviewer D3 2026-12-12): 4400 is levied in Switzerland: the federal stamp duties (StG 1973: Emissionsabgabe, Umsatzabgabe, Versicherungspraemienabgabe), and ChGlobal.Cover computes the stamp duty on insurance premiums under 4400; the canton of Zurich levies no real-estate transfer tax, which is what the removed absence said
    notes := ["Switzerland 2026: kernel 2.10.0 dated model; family statuses in ChGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ChGlobal.Y2026.Cantons.lumpSumNotes g ++ ChGlobal.K3Records17.notes26 g ++ ChGlobal.Consumption.unsupported args g ++ ChGlobal.Capital.unsupported args g ++ ChGlobal.Corporate.unsupported args g ++ ChGlobal.Social.unsupported args g ++ ChGlobal.Y2026.Wealth.unsupported g ++ (if g.household.adults.any (·.selfEmployment > 0) then ["Self-employment2026AHV/IV/EO:leaflet2.02rates/minimumread; ordinaryfull-yearage18..63/zeroequityprofile retained. Originalincome/addback/CHF100rounding carried forward,2026unverified; age64+/partialperiods/FAK/administrationfees notpriced."] else []) ++ ChGlobal.Y2026.Cantons.unsupported g ++ ChGlobal.Y2026.Req44PrivateInterestCap.unsupported g ++ ChGlobal.Y2026.Req89VsWealth.unsupported g ++ ChGlobal.Y2026.Req90NwPit.unsupported g ++ ChGlobal.Y2026.Req95GlPit.unsupported g }

def model : GlobalModel := ChGlobal.Cover.wrapModel 2026 (ChGlobal.model0.forYear plan)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ChGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on every contribution def and static contribution list of the model, picking a contribution by its typed id (`isContrib`) selects exactly the contributions its name did)
#guard [ChGlobal.Social.c0, ChGlobal.Social.c1].all fun c => (c.name == ChGlobal.Social.c0.name) == c.isContrib ChGlobal.Social.c0
#guard (ChGlobal.Social.contribs.map (·.1)).all fun c => (c.name == ChGlobal.Social.c0.name) == c.isContrib ChGlobal.Social.c0
#guard ChGlobal.Social.c0.id.isSome
#guard [ChGlobal.Social.c0, ChGlobal.Social.c1].all fun c => (c.name == ChGlobal.Social.c1.name) == c.isContrib ChGlobal.Social.c1
#guard (ChGlobal.Social.contribs.map (·.1)).all fun c => (c.name == ChGlobal.Social.c1.name) == c.isContrib ChGlobal.Social.c1
#guard ChGlobal.Social.c1.id.isSome
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard ChGlobal.model0.families.all fun f => (f.name == "4300 Erbschafts- und Schenkungssteuer (Kanton Zürich)") == (f.id == some ChGlobal.FamilyIds.fam4300ErbschaftsUndSchenkungssteuerKant)
#guard model.families.all fun f => (f.name == "4300 Erbschafts- und Schenkungssteuer (Kanton Zürich)") == (f.id == some ChGlobal.FamilyIds.fam4300ErbschaftsUndSchenkungssteuerKant)
end ChGlobal.Y2026

namespace ChGlobal
open TaxKernel TaxKernel.Global

/-- Switzerland with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end ChGlobal
