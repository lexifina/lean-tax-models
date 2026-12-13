import DeGlobal.Model
import DeGlobal.Y2026.Consumption
import DeGlobal.Y2026.Social
import DeGlobal.Y2026.Gains
import TaxKernel.Keys
import TaxKernel.KeyRead
import DeGlobal.MinijobLevies
import DeGlobal.Social
import DeGlobal.FamilyIds

/-!
# Germany: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/de.json` (germany-law bund/gesetze HEAD 2026-11). Ledger: `y2026/ledger/CHANGES.jsonl` (cc de).

| 2025 family | 2026 | evidence |
|---|---|---|
| PIT (1.x `detax`) | changed | 1.x copy, `Y2026/Pit/Years.lean` `y2026` (tariff, Kinderfreibetrag, Kindergeld, SolZ, SV 2026; builder 2) |
| 1200 KSt, SolZ, GewSt | unchanged | KStG § 23 (1) 15 %, SolZG § 4, GewStG § 16 (4) 200 % (280 % from 2027) |
| 1100 Veräußerungsgewinne | changed (stacked on the 2026 PIT) | `Y2026.Gains` |
| 5111 USt, 5121 EnergieSt | changed: restaurants 7 % | `Y2026.Consumption` |
| 4300 ErbSt | unchanged | ErbStG §§ 16, 19 in the 2026 text |
| 4400 GrESt | unchanged (A) | GrEStG § 11 untouched; Land rate by input (builder 4) |
| 5121 TabSt, AlkSt | changed: TabSt lit. e 2026 (builder 4); AlkSt unchanged | `Y2026.Consumption.tobaccoAlcohol` |
| 1200 Kapitalertragsteuer / Abzugsteuer (§ 50a) | unchanged | EStG §§ 32d, 43a, 50a not amended 2025-26 |
| 1200 Solidaritätszuschlag on withholding | unchanged | SolZG § 4 5,5 % |
| 2200/3000 employer contributions | changed: BBG 101 400 / 69 750, minijob 603 € | `Y2026.Social` |
| 4100 Grundsteuer (Berlin) | unchanged (B) | HG 26/27 § 4 (1) Nr. 2: 470 % (research reviewer H2) |
| 5200 Kraftfahrzeugsteuer | unchanged | § 9 unchanged (research errata); § 3d extension |
-/

namespace DeGlobal.Y2026
open TaxKernel TaxKernel.Global

def ev (s : String) : String := s ++ " (germany-law bund/gesetze, consolidated text HEAD 2026-11; y2026/research/de.json)"

/-- 2026 PIT evidence (appended to the line). -/
def pitEvidence : String :=
  "EStG § 32a (1) ab VZ 2026, § 32 (6) 3 414, § 66 (1) 259, SolZG § 3 (3) 20 350 / 40 700 (germany-law estg/solzg at HEAD; research de.json pit, A); SVBezGrV 2026 §§ 1, 4 (germany-law svbezgrv_2026); KV Zusatzbeitrag 2,9 % (BMG 7.11.2025, errata A); RV 18,6 % (SGB VI § 158, B)"

/-- A household line for the guards. -/
def hhJ (s : String) : Lean.Json := (Lean.Json.parse s).toOption.getD Lean.Json.null
def has (j : Lean.Json) (sub : String) : Bool := (j.compress.splitOn sub).length > 1

def familyYear (n : String) : FamilyYear :=
  match n with
  | "4100 Grundsteuer (Berlin)" =>
    .same "Haushaltsgesetz 2026/2027 § 4 (1) Nr. 2 (GVBl. 2025 S. 671): Hebesatz 470 % for 2026 and 2027, as 2025 (A); GrStG §§ 13, 25 and BlnGrStMG § 1 (1) Messzahlen not re-read in a 2026 version (research reviewer H2, B)"
  | "1200 KSt, SolZ, GewSt" =>
    .same (ev "KStG § 23 (1) 15 % (as amended by G v. 14.7.2025, BGBl. 2025 I Nr. 161: cut only from 2028); SolZG § 4 5,5 %; GewStG § 11 (2) 3,5 %, § 16 (4) Mindesthebesatz 200 % for 2026 (280 % from 2027, § 36 (5b)): unchanged")
  | "5111 USt, 5121 EnergieSt" => .replace [Consumption.consumption]
  | "4300 ErbSt" =>
    .same (ev "ErbStG § 16 Freibeträge (500 000 / 400 000 / 200 000 / 100 000 / 20 000 €) and § 19 Steuersätze in the 2026 text: unchanged")
  | "5121 TabSt, AlkSt" => .replace [Consumption.tobaccoAlcohol]
  | "1200 Kapitalertragsteuer / Abzugsteuer (§ 50a) (pass 8)" =>
    .same (ev "EStG § 32d (1) 25 %, § 43a, § 50a: no 2025-26 amendment of the rates (grade B, § 43a not re-read)")
  | "1200 Solidaritätszuschlag on withholding (pass 8)" =>
    .same (ev "SolZG §§ 3, 4 (5,5 % of the withheld tax) in the 2026 text: unchanged")
  | "2200/3000 employer contributions" => .replace Social.families
  | "5200 Kraftfahrzeugsteuer (pass 9)" =>
    .same (ev "KraftStG § 9 rates unchanged for 2026 (germany-law kraftstg, research errata 2026-11-22); § 3d EV exemption extended (first registration to 31.12.2030, exemption to 31.12.2035): the model's 2025 rule already exempts EVs registered in 2025-2026")
  | "1100 Veräußerungsgewinne" => .replace [DeGlobal.Y2026.capitalGains]
  | "4400 GrESt" =>
    .same "GrEStG § 11 (3,5 %) untouched in the 2026 text (research reviewer H errata, A); a Land's own rate by input deGrEStRateBp as in 2025 (builder 4)"
  | _ => .unknown

def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Vermögensteuer not levied: no 2025-26 act revives it (germany-law amending commits listed; grade B)" }],
    notes := ["DE 2026: kernel 2.10.0 dated model; family statuses in DeGlobal/Y2026/Model.lean; 2026 PIT: the 1.x model copied, VZ 2026 parameters patched (Y2026/Pit/Years.lean)"],
    keepUnsupported := false,
    unsupported := fun args g =>
      Consumption.unsupported args g ++ DeGlobal.Corporate.unsupported args g ++ DeGlobal.Social.unsupported args g
      ++ DeGlobal.sameYearGiftUnsupported g -- ErbStG §14(1): same-party facts required in 2026 too
      ++ (if args.any (·.startsWith "--kist=") then ["6000 Kirchensteuer: 2026 rate not read (grade C); the PIT line applies the --kist rate as in 2025"] else [])
      ++ ["1100 ESt 2026: Entfernungspauschale (0,38 € from km 1) not modelled (no commuting input); § 22 / § 24a cohort tables as in 2025"] }

/-- Rundfunkbeitrag (broadcasting contribution), counted here as a tax: Rundfunkbeitragsstaatsvertrag § 2 (1): «Im
privaten Bereich ist für jede Wohnung von deren Inhaber (Beitragsschuldner) ein Rundfunkbeitrag zu entrichten»; € 18.36 a
month (ARD ZDF Deutschlandradio Beitragsservice), € 220.32 a year, one per dwelling whatever the number of residents or
devices. § 4: exemption on application for recipients of the listed benefits (Bürgergeld, Grundsicherung, Sozialhilfe,
BAföG away from the parents, and others): household key `deRundfunkExempt`. A household line is taken to hold one
dwelling (`deNoOwnDwelling` true: none, e.g. living in another holder's dwelling). Legally a contribution, not a tax
(BVerfG 18 July 2018, 1 BvR 1675/16). -/
def rundfunk26 : Family :=
  { name := "5200 Rundfunkbeitrag (broadcasting contribution)", covers := [.useOfGoods],
    run := fun _ g _ =>
      if g.entity == .company || g.year != 2026 || g.household.adults.isEmpty ||
          TaxKernel.K.«deRundfunkExempt».bool g.household.raw || TaxKernel.K.«deNoOwnDwelling».bool g.household.raw then [] else
      [flatCharge .useOfGoods "Rundfunkbeitrag (broadcasting contribution, one per dwelling)" 220 (level := .state)
        (statute := "Rundfunkbeitragsstaatsvertrag §§ 2, 4; € 18.36 a month (€ 220.32 a year) per dwelling")] }

def model : GlobalModel := { (DeGlobal.fullModel.forYear plan) with families := (DeGlobal.fullModel.forYear plan).families ++ [rundfunk26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (DeGlobal.fullModel.families.filter plan.isUnknown).map (·.name)
  == []
#guard model.year == 2026
-- PIT 2026 (builder 2): employee 60 000: tariff 2026 and KV Zusatzbeitrag 2,9 % (2025: 9 570, KV 5 130)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hhJ "{\"id\":\"a\",\"adults\":[{\"age\":40,\"wages\":60000}]}")) == 9399
#guard jsonIncomeTax (origLine [] (hhJ "{\"id\":\"a\",\"adults\":[{\"age\":40,\"wages\":60000}]}")) == 9570
#guard has (pitLine26 [] (hhJ "{\"id\":\"a\",\"adults\":[{\"age\":40,\"wages\":60000}]}")) "\"KV\":5250"
-- KV ceiling 69 750 (2025: 66 150): 8,75 % x 69 750 = 6 103,13
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard has (pitLine26 [] (hhJ "{\"id\":\"a\",\"adults\":[{\"age\":40,\"wages\":90000}]}")) "\"KV\":6103.13"
-- Minijob 7 200 a year: within 12 x 603 in 2026 (no employee contributions), above 12 x 556 in 2025
#guard has (pitLine26 [] (hhJ "{\"id\":\"a\",\"adults\":[{\"age\":40,\"wages\":7200}]}")) "\"KV\":0,"
#guard !has (origLine [] (hhJ "{\"id\":\"a\",\"adults\":[{\"age\":40,\"wages\":7200}]}")) "\"KV\":0,"
-- Kindergeld 259 a month: two children, 12 x 2 x 259 = 6 216
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard has (pitLine26 [] (hhJ "{\"id\":\"a\",\"married\":true,\"adults\":[{\"age\":40,\"wages\":40000},{\"age\":40,\"wages\":0}],\"children\":[{\"age\":5},{\"age\":8}]}")) "\"kindergeldPaid\":6216"
-- nothing changed: a household with no income pays nothing in either year
#guard jsonIncomeTax (pitLine26 [] (hhJ "{\"id\":\"a\",\"adults\":[{\"age\":40,\"wages\":0}]}")) == jsonIncomeTax (origLine [] (hhJ "{\"id\":\"a\",\"adults\":[{\"age\":40,\"wages\":0}]}"))
-- Separate assessment (§ 26a): married couple with 1 child gets half child allowances each, no § 24b relief, no childless PV surcharge
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hhJ "{\"id\":\"a\",\"married\":true,\"assessmentUnit\":\"separate\",\"adults\":[{\"age\":40,\"wages\":50025},{\"age\":40,\"wages\":16675}],\"children\":[{\"age\":4}]}")) == 6924
#guard jsonIncomeTax (pitLine26 [] (hhJ "{\"id\":\"a\",\"married\":true,\"adults\":[{\"age\":40,\"wages\":50025},{\"age\":40,\"wages\":16675}],\"children\":[{\"age\":4}]}")) == 6174

-- provenance: property (L057 reviewer D13: on every contribution def and static contribution list of the model, picking a contribution by its typed id (`isContrib`) selects exactly the contributions its name did)
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.MinijobLevies.u2.name) == c.isContrib DeGlobal.MinijobLevies.u2
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.MinijobLevies.u2.name) == c.isContrib DeGlobal.MinijobLevies.u2
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.MinijobLevies.u2.name) == c.isContrib DeGlobal.MinijobLevies.u2
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.MinijobLevies.u2.name) == c.isContrib DeGlobal.MinijobLevies.u2
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.MinijobLevies.u2.name) == c.isContrib DeGlobal.MinijobLevies.u2
#guard DeGlobal.MinijobLevies.u2.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Social.c0.name) == c.isContrib DeGlobal.Social.c0
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c0.name) == c.isContrib DeGlobal.Social.c0
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Social.c0.name) == c.isContrib DeGlobal.Social.c0
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c0.name) == c.isContrib DeGlobal.Social.c0
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Social.c0.name) == c.isContrib DeGlobal.Social.c0
#guard DeGlobal.Social.c0.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Social.c1_2025.name) == c.isContrib DeGlobal.Social.c1_2025
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c1_2025.name) == c.isContrib DeGlobal.Social.c1_2025
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Social.c1_2025.name) == c.isContrib DeGlobal.Social.c1_2025
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c1_2025.name) == c.isContrib DeGlobal.Social.c1_2025
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Social.c1_2025.name) == c.isContrib DeGlobal.Social.c1_2025
#guard DeGlobal.Social.c1_2025.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Social.c2.name) == c.isContrib DeGlobal.Social.c2
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c2.name) == c.isContrib DeGlobal.Social.c2
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Social.c2.name) == c.isContrib DeGlobal.Social.c2
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c2.name) == c.isContrib DeGlobal.Social.c2
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Social.c2.name) == c.isContrib DeGlobal.Social.c2
#guard DeGlobal.Social.c2.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Social.c3.name) == c.isContrib DeGlobal.Social.c3
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c3.name) == c.isContrib DeGlobal.Social.c3
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Social.c3.name) == c.isContrib DeGlobal.Social.c3
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c3.name) == c.isContrib DeGlobal.Social.c3
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Social.c3.name) == c.isContrib DeGlobal.Social.c3
#guard DeGlobal.Social.c3.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Social.c4.name) == c.isContrib DeGlobal.Social.c4
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c4.name) == c.isContrib DeGlobal.Social.c4
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Social.c4.name) == c.isContrib DeGlobal.Social.c4
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.c4.name) == c.isContrib DeGlobal.Social.c4
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Social.c4.name) == c.isContrib DeGlobal.Social.c4
#guard DeGlobal.Social.c4.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Social.mU1.name) == c.isContrib DeGlobal.Social.mU1
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.mU1.name) == c.isContrib DeGlobal.Social.mU1
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Social.mU1.name) == c.isContrib DeGlobal.Social.mU1
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.mU1.name) == c.isContrib DeGlobal.Social.mU1
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Social.mU1.name) == c.isContrib DeGlobal.Social.mU1
#guard DeGlobal.Social.mU1.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Social.mU2.name) == c.isContrib DeGlobal.Social.mU2
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.mU2.name) == c.isContrib DeGlobal.Social.mU2
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Social.mU2.name) == c.isContrib DeGlobal.Social.mU2
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Social.mU2.name) == c.isContrib DeGlobal.Social.mU2
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Social.mU2.name) == c.isContrib DeGlobal.Social.mU2
#guard DeGlobal.Social.mU2.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Y2026.Social.c0.name) == c.isContrib DeGlobal.Y2026.Social.c0
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c0.name) == c.isContrib DeGlobal.Y2026.Social.c0
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c0.name) == c.isContrib DeGlobal.Y2026.Social.c0
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c0.name) == c.isContrib DeGlobal.Y2026.Social.c0
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c0.name) == c.isContrib DeGlobal.Y2026.Social.c0
#guard DeGlobal.Y2026.Social.c0.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Y2026.Social.c1.name) == c.isContrib DeGlobal.Y2026.Social.c1
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c1.name) == c.isContrib DeGlobal.Y2026.Social.c1
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c1.name) == c.isContrib DeGlobal.Y2026.Social.c1
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c1.name) == c.isContrib DeGlobal.Y2026.Social.c1
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c1.name) == c.isContrib DeGlobal.Y2026.Social.c1
#guard DeGlobal.Y2026.Social.c1.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Y2026.Social.c2.name) == c.isContrib DeGlobal.Y2026.Social.c2
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c2.name) == c.isContrib DeGlobal.Y2026.Social.c2
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c2.name) == c.isContrib DeGlobal.Y2026.Social.c2
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c2.name) == c.isContrib DeGlobal.Y2026.Social.c2
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c2.name) == c.isContrib DeGlobal.Y2026.Social.c2
#guard DeGlobal.Y2026.Social.c2.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Y2026.Social.c3.name) == c.isContrib DeGlobal.Y2026.Social.c3
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c3.name) == c.isContrib DeGlobal.Y2026.Social.c3
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c3.name) == c.isContrib DeGlobal.Y2026.Social.c3
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c3.name) == c.isContrib DeGlobal.Y2026.Social.c3
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c3.name) == c.isContrib DeGlobal.Y2026.Social.c3
#guard DeGlobal.Y2026.Social.c3.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Y2026.Social.c4.name) == c.isContrib DeGlobal.Y2026.Social.c4
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c4.name) == c.isContrib DeGlobal.Y2026.Social.c4
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c4.name) == c.isContrib DeGlobal.Y2026.Social.c4
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c4.name) == c.isContrib DeGlobal.Y2026.Social.c4
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.c4.name) == c.isContrib DeGlobal.Y2026.Social.c4
#guard DeGlobal.Y2026.Social.c4.id.isSome
#guard [DeGlobal.MinijobLevies.u2, DeGlobal.Social.c0, DeGlobal.Social.c1, DeGlobal.Social.c1_2025, DeGlobal.Social.c2, DeGlobal.Social.c3, DeGlobal.Social.c4, DeGlobal.Social.m0, DeGlobal.Social.m1, DeGlobal.Social.mU1, DeGlobal.Social.mU2, DeGlobal.Y2026.Social.c0, DeGlobal.Y2026.Social.c1, DeGlobal.Y2026.Social.c2, DeGlobal.Y2026.Social.c3, DeGlobal.Y2026.Social.c4, DeGlobal.Y2026.Social.mU1_26].all fun c => (c.name == DeGlobal.Y2026.Social.mU1_26.name) == c.isContrib DeGlobal.Y2026.Social.mU1_26
#guard (DeGlobal.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.mU1_26.name) == c.isContrib DeGlobal.Y2026.Social.mU1_26
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (DeGlobal.Social.minijob.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.mU1_26.name) == c.isContrib DeGlobal.Y2026.Social.mU1_26
#guard (DeGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.mU1_26.name) == c.isContrib DeGlobal.Y2026.Social.mU1_26
#guard (DeGlobal.Y2026.Social.minijob26.map (·.1)).all fun c => (c.name == DeGlobal.Y2026.Social.mU1_26.name) == c.isContrib DeGlobal.Y2026.Social.mU1_26
#guard DeGlobal.Y2026.Social.mU1_26.id.isSome
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard DeGlobal.fullModel.families.all fun f => (f.name == "1200 KSt, SolZ, GewSt") == (f.id == some DeGlobal.FamilyIds.fam1200KstSolzGewst)
#guard model.families.all fun f => (f.name == "1200 KSt, SolZ, GewSt") == (f.id == some DeGlobal.FamilyIds.fam1200KstSolzGewst)
#guard DeGlobal.fullModel.families.all fun f => (f.name == "4300 ErbSt") == (f.id == some DeGlobal.FamilyIds.fam4300Erbst)
#guard model.families.all fun f => (f.name == "4300 ErbSt") == (f.id == some DeGlobal.FamilyIds.fam4300Erbst)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard DeGlobal.fullModel.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some DeGlobal.FamilyIds.fam22003000EmployerContributions)
#guard model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some DeGlobal.FamilyIds.fam22003000EmployerContributions)
end DeGlobal.Y2026

namespace DeGlobal
open TaxKernel TaxKernel.Global

/-- Germany with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := fullModel, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = fullModel := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 fullModel args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end DeGlobal
