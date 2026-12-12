import PlGlobal.Model
import PlGlobal.Y2026.PitLine
import PlGlobal.Y2026.Consumption
import PlGlobal.Y2026.Corporate
import PlGlobal.Y2026.Social
import PlGlobal.Y2026.Property
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Poland: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Every 2025 family has a 2026 status (`plan.families`; checked by the `#guard` below), each with the 2026 text read
(`y2026/pl_s1/law/`, api.sejm.gov.pl ELI; ledger rows in `y2026/ledger/CHANGES.jsonl`):

| 2025 family | 2026 | evidence |
|---|---|---|
| PIT (1.x, `ofLine`) | changed: `Y2026.pitLine26` (the 1.x copy with 2026 parameters) | `pitEvidence` |
| 5111 VAT, 5121 akcyza | changed: `Y2026.Consumption` | VAT art. 113 (240 000 zł); akcyza art. 165a lit. e; M.P. 2025 poz. 1238 |
| 1200 CIT + dividend WHT | changed: `Y2026.Corporate` (banks 30 %, cooperative banks 27 %) | Dz.U. 2025 poz. 1658 |
| 1200 WHT interest, royalties, services | unchanged | CIT t.j. Dz.U. 2026 poz. 554 art. 21; PIT t.j. Dz.U. 2026 poz. 592 art. 29, 30a |
| 1100 gains (art. 30b, 30e) | unchanged | PIT t.j. Dz.U. 2026 poz. 592 |
| 2200 employer contributions | changed: `Y2026.Social` (ceiling 282 600 zł) | M.P. 2025 poz. 1206 |
| 4400 PCC | unchanged | PCC t.j. Dz.U. 2026 poz. 191 art. 7 |
| 4100 podatek od nieruchomości | changed: `Y2026.Property` (maxima 1,25 / 0,77 zł) | M.P. 2025 poz. 726 |
| 4300 spadki i darowizny | unchanged | t.j. Dz.U. 2026 poz. 478 |
| 5121 akcyza samochodów, 5200 transport | unchanged | akcyza t.j. Dz.U. 2026 poz. 412; upol t.j. Dz.U. 2025 poz. 707 |
| new: podatek od nadzwyczajnych zysków (fuel) | not modelled (grade C) | Dz.U. 2026 poz. 1287 |
-/

namespace PlGlobal.Y2026
open TaxKernel TaxKernel.Global

def pitEvidence : String :=
  "PIT t.j. Dz.U. 2026 poz. 592 (art. 27 ust. 1, art. 22 ust. 2, art. 21 ust. 1 pkt 148 and ust. 44, art. 27f, art. 30a-30c unchanged); SUS ceiling 282 600 zł and 9420 zł (M.P. 2025 poz. 1206); minimum wage 4806 zł (Dz.U. 2025 poz. 1242); zdrowotna art. 79, 81 ust. 2b, 2d, 2e (t.j. Dz.U. 2025 poz. 1461; 2025-only 75 % rule of Dz.U. 2024 poz. 1915 art. 4 lapsed), GUS Q4 2025 wage 9228,64 zł (M.P. 2026 poz. 117), liniowy health cap 14 100 zł (M.P. 2025 poz. 1274); IKZE 11 304 / 16 956 zł (M.P. 2025 poz. 1156); 800+ (t.j. Dz.U. 2026 poz. 508 art. 5 ust. 1); Dobry start 300 zł (Dz.U. 2021 poz. 1092 § 5, as amended by Dz.U. 2026 poz. 866)"

def newTaxes (g : CanonGlobal) : List String :=
  if g.entity == .company then
    ["6000 Podatek od nadzwyczajnych zysków ze zbycia paliw ciekłych (ustawa z 18.9.2026, Dz.U. 2026 poz. 1287: tax year 1.3.2026-31.3.2027, 60 % of the excess margin on fuel sales, in force 1.11.2026): 2026 not modelled (grade C)"]
  else []

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 VAT, 5121 akcyza" => .replace Consumption.families
  | "1200 Podatek dochodowy od osób prawnych" => .replace Corporate.families
  | "1200 Zryczałtowany podatek (odsetki, należności licencyjne, usługi) (pass 8)" =>
    .same "CIT art. 21 ust. 1 pkt 1, 2a (20 %) as in t.j. Dz.U. 2026 poz. 554; PIT art. 29 ust. 1, art. 30a ust. 1 as in t.j. Dz.U. 2026 poz. 592: unchanged"
  | "1100 zyski kapitałowe i zbycie nieruchomości" =>
    .same "PIT art. 10 ust. 1 pkt 8, art. 30b ust. 1, art. 30e ust. 1 (19 %) as in t.j. Dz.U. 2026 poz. 592: unchanged"
  | "2200/3000 employer contributions" => .replace Social.families
  | "4400 transfer duties" => .same "PCC art. 7 ust. 1 pkt 1 lit. a (2 %) as in t.j. Dz.U. 2026 poz. 191: unchanged"
  | "4100 Podatek od nieruchomości (local rate input, framework pass)" => .replace Property.families
  | "4300 Podatek od spadków i darowizn" =>
    .same "art. 4a, 9 ust. 1, 14, 15 as in t.j. Dz.U. 2026 poz. 478: unchanged (Dz.U. 2025 poz. 1854 and 2026 poz. 775 change procedure and exempt flood-aid gifts)"
  | "5121 Akcyza od samochodów osobowych (pass 11)" =>
    .same "ustawa o podatku akcyzowym art. 100, 104, 105, 109a, 163a as in t.j. Dz.U. 2026 poz. 412: unchanged"
  | "5200 Podatek od środków transportowych (pass 11)" =>
    .same "ustawa o podatkach i opłatach lokalnych art. 8 (t.j. Dz.U. 2025 poz. 707; its only later amendment, Dz.U. 2026 poz. 1354, applies from 2027): unchanged"
  | "6000 danina solidarnościowa (art. 30h)" => .same "ustawa o PIT art. 30h: unchanged for 2026 (4 % above 1 000 000 zł)"
  | _ => .unknown

def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "no tax on an individual's net wealth: none of the 2025-2026 acts amending the Polish tax acts (Dz.U. ELI scan, y2026/pl_s1/eli/scan.json) introduces one; the TEDB list of 1.7.2025 has none (grade B)" }],
    notes := ["PL 2026: kernel 2.10.0 dated model; family statuses in PlGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g =>
      PlGlobal.base.unsupported args g ++ Consumption.unsupported args g ++ PlGlobal.Corporate.unsupported args g
      ++ PlGlobal.Capital.unsupported args g ++ PlGlobal.Social.unsupported args g ++ Property.unsupported args g
      ++ PlGlobal.Wealth.unsupported args g ++ PlGlobal.Other.unsupported args g ++ Corporate.notes g ++ newTaxes g }

-- PIT t.j. Dz.U. 2026 poz. 592 art. 30 ust. 1 pkt 14, ust. 3, ust. 8; ustawa o IKE i IKZE t.j. Dz.U. 2026 poz. 91 art. 34a ust. 1:
-- 10 % flat tax on qualifying IKZE payouts (without deducting costs, not combined with art. 27 scale income; no NFZ health contribution).
set_option linter.unusedVariables false in
def ikzePayout26 : Family :=
  { name := "1100 zryczałtowany podatek od wypłaty z IKZE (art. 30 ust. 1 pkt 14)", covers := [],
    run := fun args g prev =>
      if g.entity == .company then [] else
      let vH := TaxKernel.K.«plIkzePayout».int g.household.raw
      let base := pos (if vH != 0 then vH else TaxKernel.K.«plIkzePayout».int g.raw)
      if base == 0 then [] else
      [flatCharge .pit "Zryczałtowany podatek od wypłaty z IKZE (10 %, art. 30 ust. 1 pkt 14)"
         (divR .halfUp (10 * base) 100)
         (statute := "ustawa o PIT t.j. Dz.U. 2026 poz. 592 art. 30 ust. 1 pkt 14, ust. 3, ust. 8")] }

def model : GlobalModel :=
  let m0 := PlGlobal.model0.forYear plan
  PlGlobal.Cover.wrapModel 2026 { m0 with families := m0.families ++ [ikzePayout26] }

-- every 2025 family has a 2026 status (none falls back to "not read")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard PlGlobal.model0.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

/-! ## PIT 2026 guards (statute values and the year boundary) -/

def hhLine (adults : String) (extra : String := "") : Lean.Json :=
  match Lean.Json.parse ("{\"id\":\"g\",\"adults\":" ++ adults ++ extra ++ "}") with
  | .ok j => j | .error _ => Lean.Json.null
def f26 (j : Lean.Json) (k : String) : Int := intField (pitLine26 [] j) k
def f25 (j : Lean.Json) (k : String) : Int := intField (PlGlobal.pitLine [] j) k

-- employee, 300 000 zł: emerytalne + rentowe on the ceiling (2026: 282 600 x 11,26 % = 31 820,76; 2025: 260 190 x
-- 11,26 % = 29 297,39), chorobowe 7350, health 9 % of the rest: 2026 62 645, 2025 60 349
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard f26 (hhLine "[{\"age\":40,\"wages\":300000}]") "employeeSocial" == 62645
#guard f25 (hhLine "[{\"age\":40,\"wages\":300000}]") "employeeSocial" == 60349
-- below both ceilings nothing changes: 100 000 zł
#guard f26 (hhLine "[{\"age\":40,\"wages\":100000}]") "employeeSocial" == f25 (hhLine "[{\"age\":40,\"wages\":100000}]") "employeeSocial"
#guard f26 (hhLine "[{\"age\":40,\"wages\":100000}]") "incomeTax" == f25 (hhLine "[{\"age\":40,\"wages\":100000}]") "incomeTax"
-- Health Act art. 81 ust. 2d and Dz.U. 2024 poz. 1915 art. 4 ust. 2 lit. a ("od dnia 1 lutego 2025 r. do dnia 31 stycznia 2026 r."):
-- self-employed (skala, no ZUS), low income: 2026 January 314,96 + 11 x 432,54 = 5072,90; 2025 January 381,78 + 11 x 314,96 = 3846,34.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard f26 (hhLine "[{\"age\":40,\"selfEmployment\":10000,\"plZus\":\"none\"}]") "employeeSocial" == 5073
#guard f25 (hhLine "[{\"age\":40,\"selfEmployment\":10000,\"plZus\":\"none\"}]") "employeeSocial" == 3846
-- ryczałt, revenue 100 000 zł (band 2): 12 x 9 % x 9228,64 = 12 x 830,58 = 9966,96 (2025: 12 x 769,43 = 9233,16)
#guard f26 (hhLine "[{\"age\":40,\"selfEmployment\":100000,\"plRegime\":\"ryczalt\",\"plZus\":\"none\"}]") "employeeSocial" == 9967
#guard f25 (hhLine "[{\"age\":40,\"selfEmployment\":100000,\"plRegime\":\"ryczalt\",\"plZus\":\"none\"}]") "employeeSocial" == 9233
-- standard ZUS of the self-employed on 60 % of 9420 zł = 5652 zł a month: (19,52 + 8 + 1,67 + 2,45) % = 1787,16 zł a
-- month, 21 445,92 a year, + Fundusz Pracy 2,45 % = 138,47 zł a month (1661,64); health 9 % of the income after social
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (f26 (hhLine "[{\"age\":40,\"selfEmployment\":200000,\"plZus\":\"standard\"}]") "employeeSocial")
  - (f25 (hhLine "[{\"age\":40,\"selfEmployment\":200000,\"plZus\":\"standard\"}]") "employeeSocial") > 0
#guard (hhLine "[{\"age\":40}]" |> fun j => (pitLine26 [] j).getObjValD TaxKernel.K.«detail».name |>.getObjValD TaxKernel.K.«taxYear».name)
  == Lean.Json.str "2026 (calendar year); PIT t.j. Dz.U. 2026 poz. 592"

end PlGlobal.Y2026

namespace PlGlobal
open TaxKernel TaxKernel.Global

/-- Poland with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end PlGlobal
