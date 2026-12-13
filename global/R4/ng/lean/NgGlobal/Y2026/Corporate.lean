import NgGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Nigeria 2026: 1200 Companies income tax and the development levy (Nigeria Tax Act 2025)

Research `y2026/research/ng.json` entries 2 and 8 (grade A for the rates): CITA repealed; NTA s. 56: "(a) small company:
0 %; (b) any other company: 30 %" (the cut to 25 % needs a presidential order: none read); small company = gross
turnover not above N100 m and total fixed assets not above N250 m (s. 201); the medium band is gone. The CITA s. 33
minimum tax (0,5 % of turnover) is not in the NTA as read (research: "confirm": grade B for its absence); the s. 57
minimum effective rate (15 %, large groups and turnover of N50 bn or more) is not modelled. NTA s. 59 (1): development
levy of 4 % of the assessable profits of every company other than a small or non-resident company (replaces the
tertiary education tax, repealed by s. 196 (5)). The input has total assets only: fixed assets are taken as the total
(flagged when it decides). Builder 2. -/

/- Owner NG correction from R4/specs/pkgs/ng.json, materialized by
owners/NG/tools/materialize_development_base.py: NTA2025 s20-22,27,59.
2026 declared ordinary assessable base and explicit non-resident/HCT exceptions.
2025 TET is separate and unchanged: full CITA base source remains unread.
Both primary copies agree on4% and these exceptions; existing small-company
version/assets proxy and specialised-income limitations remain qualified.
Operative source, years and conditions: DEVELOPMENT_BASE.md. -/

namespace NgGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global

def small26 (co : Company) : Bool := decide (co.turnover ≤ 100000000) && decide (co.assets ≤ 250000000)

def citSmall : CorpRegime := { NgGlobal.citB0 with name := "Companies income tax (small company: 0 %, NTA 2025 s. 56 (a))" }

-- provenance: property (well-formedness of the parameter record)
theorem citSmall_valid : TaxKernel.Global.CorpRegime.wf citSmall = true := by decide
def citOther : CorpRegime := { NgGlobal.citB2 with name := "Companies income tax (30 %, NTA 2025 s. 56 (b))" }

-- provenance: property (well-formedness of the parameter record)
theorem citOther_valid : TaxKernel.Global.CorpRegime.wf citOther = true := by decide

def pick26 (co : Company) : CorpRegime × R4.MinTax := (if small26 co then citSmall else citOther, NgGlobal.minB0)

def citStatute : String :=
  "Nigeria Tax Act 2025 s. 56 (a) 0 % small company, (b) 30 % any other company; s. 201 'small company' (turnover ≤ N100 m, fixed assets ≤ N250 m); in force 1.1.2026 (commencement printed in Act heading; CITA repealed, s. 195); actual current official NASS download11249 read 26November2026, SHA256 41abf6887bc58a3c97116fd9a048aa91ad49c1cab156f39065a58401c0fce94f. This version has N100 m turnover/N250 m fixed assets and s.57 N50 bn threshold; different held vf4 print SHA256 f15edd3bc428d03fddbac7dae9d5c7025c161bc02a04e42e3123975553965b91 has different thresholds/numbering. No later presidential rate order read. Fixed-asset input proxy and minimum-rate coverage are qualified in unsupported output"

/-- Declared ordinary assessable profits, before loss and capital-allowance deductions (NTA27(1)). -/
def devAssessable (co : Company) : Int := pos (co.profit + co.addBacks - co.exemptIncome)

def jBoolFalse (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok (.bool false) => true | _ => false

def coJson (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null

/-- NTA 2025 NASS s. 201 / LIRS s. 202: "provided that any business providing professional services shall not be classified as a small company". -/
def isProfServices (g : CanonGlobal) : Bool :=
  let cj := coJson g
  let sec := let s := TaxKernel.K.«sector».str cj; if s.isEmpty then TaxKernel.K.«sector».str g.raw else s
  let secs : List String := (if sec.isEmpty then [] else [sec]) ++
    ((TaxKernel.K.«sectors».arr cj).toList.filterMap fun j => match j with | .str s => some s | _ => none)
  let ak := let s := TaxKernel.K.«activityKind».str cj; if s.isEmpty then TaxKernel.K.«activityKind».str g.raw else s
  let ek := let s := TaxKernel.K.«entityKind».str cj; if s.isEmpty then TaxKernel.K.«entityKind».str g.raw else s
  g.company.flags.contains "professionalServices" || TaxKernel.K.«professionalServices».bool cj ||
    secs.any (fun s => s == "professionalServices" || s == "professional") ||
    ak == "professionalServices" || ak == "professional" || ek == "professionalServices"

/- Fixer 3, 2 Dec 2026 (X-ac0a5df9): the two official prints differ. The National Assembly print (nass.gov.ng download
11249, the re-issued Gazette text, PDF made 3 January 2026) reads in s. 201: « "small company" a business that earns
gross turnover of N100,000,000 or less per annum with total fixed assets not exceeding N250,000,000. » and has no
professional-services proviso; the proviso and the N50,000,000 line stand only in the earlier LIRS print (PDF of 22 July
2025, s. 202). The model follows the National Assembly print whole: the N100 m line, no proviso. -/
def small26G (g : CanonGlobal) : Bool := small26 g.company

def pick26G (g : CanonGlobal) : CorpRegime × R4.MinTax :=
  (if small26G g then citSmall else citOther, NgGlobal.minB0)

/-- Explicit statutory exceptions on the represented company/base, not an ordinary-liability confirmation. -/
def devExcluded (co : Company) : Bool :=
  co.flags.contains "ngDevLevyNonResident" || co.flags.contains "ngDevLevyHydrocarbonBase"

/-- NTA 2025 s. 59(1): "other than small companies and non-resident companies". -/
def devExcludedG (g : CanonGlobal) : Bool :=
  let cj := coJson g
  devExcluded g.company || jBoolFalse cj "resident" || jBoolFalse g.raw "resident" ||
    TaxKernel.K.«nonResident».bool cj || TaxKernel.K.«nonResident».bool g.raw || g.company.flags.contains "nonResident"

def devLevy (co : Company) : List Charge :=
  if small26 co || devExcluded co then [] else
  [charge .cit "Development levy (4 % of assessable profits)" (devAssessable co) id (fun x => divR .down (400 * pos x) BP)
    (event := "year") (statute := "Nigeria Tax Act2025 s59(1),(4), s20-22 and27(1): 2026 development levy4%on assessable profits; small/non-resident companies excluded; HCT assessable profits excluded. Declared ordinary base is accounts profit+non-deductible addBacks-exemptIncome before losses/capital allowances. company.flags ngDevLevyNonResident establishes statutory non-residence; ngDevLevyHydrocarbonBase asserts entire represented base is HCT-assessable; mixed-profit allocation not computed. Both official LIRS/NASS2026versions read; URLs/version/hashes/conditions in owners/NG/DEVELOPMENT_BASE.md. Existing small-company version/proxy and specialised/dividend/other-claim limitations retained.")]

def devLevyG (g : CanonGlobal) : List Charge :=
  if small26G g || devExcludedG g then [] else
  [charge .cit "Development levy (4 % of assessable profits)" (devAssessable g.company) id (fun x => divR .down (400 * pos x) BP)
    (event := "year") (statute := "Nigeria Tax Act2025 s59(1),(4), s20-22 and27(1): 2026 development levy4%on assessable profits; small/non-resident companies excluded; HCT assessable profits excluded. Declared ordinary base is accounts profit+non-deductible addBacks-exemptIncome before losses/capital allowances. company.flags ngDevLevyNonResident establishes statutory non-residence; ngDevLevyHydrocarbonBase asserts entire represented base is HCT-assessable; mixed-profit allocation not computed. Both official LIRS/NASS2026versions read; URLs/version/hashes/conditions in owners/NG/DEVELOPMENT_BASE.md. Existing small-company version/proxy and specialised/dividend/other-claim limitations retained.")]

/-- NTA 2025 s. 27(1), NASS s. 27(6)(a)-(d) / LIRS s. 27(5)(a)-(d), and NASS s. 198 / LIRS s. 199 (savings): eligible unrelieved loss of a continuing trade or business is deducted from that trade or business's assessable profits in subsequent assessment years until recouped (while s. 59(1) development levy remains on assessable profits before loss deductions). -/
def coLoss26 (g : CanonGlobal) : Company :=
  let cj := coJson g
  let byYr := match cj.getObjVal? TaxKernel.K.«lossBroughtForwardByYear».name with
    | .ok o => ["2015","2016","2017","2018","2019","2020","2021","2022","2023","2024","2025","2026"].foldl (fun acc y => acc + pos (intField o y 0)) 0
    | _ => 0
  let bfRaw :=
    let x := pos (TaxKernel.K.«lossBroughtForward».int cj (TaxKernel.K.«lossBroughtForward».int g.raw 0))
    if 0 < x then x else if 0 < byYr then byYr else pos (TaxKernel.K.«priorLoss».int cj (TaxKernel.K.«priorLoss».int g.raw 0))
  let lf0 := if 0 < g.company.lossesForward then g.company.lossesForward else bfRaw
  let hasLsa := match cj.getObjVal? TaxKernel.K.«lossSetAgainst».name with
    | .ok Lean.Json.null => false | .ok _ => true
    | _ => match g.raw.getObjVal? TaxKernel.K.«lossSetAgainst».name with | .ok Lean.Json.null => false | .ok _ => true | _ => false
  let lf := if hasLsa then min lf0 (pos (TaxKernel.K.«lossSetAgainst».int cj (TaxKernel.K.«lossSetAgainst».int g.raw 0))) else lf0
  { g.company with lossesForward := lf }

def corporate : Family :=
  { name := "1200 Companies income tax", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      [R4.citCharge (pick26G g).1 (pick26G g).2 (coLoss26 g) citStatute] ++ devLevyG g }

def unsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if decide (g.company.turnover ≤ 100000000) && decide (g.company.assets > 250000000) then
    ["1200 NG CIT 2026: the small-company test reads fixed assets; total assets used (above N250 m: not small)"] else [])
  ++ (if decide (g.company.turnover ≥ 50000000000) then ["1200 NG CIT 2026: read current official NASS NTA s.57(2)(b) turnover N50 bn and 15 % minimum effective tax rate; audited-net-income/covered-tax computation not modelled"] else [])
  ++ ["1200 NG CIT 2026: read NASS NTA s.57(2)(a) also covers constituent entities of multinational groups with group turnover at least GBP750 m equivalent; group membership/turnover and life-insurance/free-zone adjustments not represented. Below the domestic turnover threshold does not establish exclusion from s.57",
      "1200 NG CIT 2026: company.assets is used as fixed assets for read s.201 N250 m small-company test; actual fixed-asset classification, later presidential 25 % rate order and later threshold regulations unread; these assumptions are carried forward, 2026 unverified",
      "1200 NG development levy 2026: declared addBacks/exemptIncome adjust accounts profit before losses and capital allowances; company.flags ngDevLevyNonResident asserts statutory non-residence, ngDevLevyHydrocarbonBase asserts entire represented base is HCT-assessable; absent flags retain ordinary domestic calculation. Mixed profits, basis-period attribution, received-dividend/final-tax and other specialised adjustments remain uncomputed; existing small-company version/assets proxy retained"]

def cit (co : Company) : Int := R4.corpTax (pick26 co).1 (pick26 co).2 co 1
-- small: 0 (2025: medium band 20 %); other: 30 %, no minimum tax (2025: 0,5 % of turnover)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit { profit := 6250000, turnover := 62500000, assets := 100000000 } == 0
#guard R4.corpTax (NgGlobal.citPick { profit := 6250000, turnover := 62500000 }).1 (NgGlobal.citPick { profit := 6250000, turnover := 62500000 }).2 { profit := 6250000, turnover := 62500000 } 1 == 1250000
#guard cit { profit := 6250000, turnover := 62500000, assets := 300000000 } == 1875000
#guard cit { profit := 20000100, turnover := 200001000 } == 6000030
#guard cit { profit := 0, turnover := 200001000 } == 0
-- turnover boundary N100 m: small at 100 000 000, 30 % above
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit { profit := 1000000, turnover := 100000000 } == 0
#guard cit { profit := 1000000, turnover := 100000001 } == 300000
#guard ((devLevy { profit := 20000100, turnover := 200001000 }).map (·.due)) == [800004]
#guard (devLevy { profit := 1000000, turnover := 50000000 }).isEmpty
-- NTA 2025 s. 201 / s. 202 professional-services proviso & s. 59(1) non-resident exclusion:
-- guard changed 2 Dec to the National Assembly print (no proviso): a professional-services company within the line is small
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "ps", entity := .company, household := { id := "ps" }, company := { profit := 10000000, turnover := 50000000, assets := 50000000 }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("activityKind", Lean.Json.str "professionalServices")])] } []).map (·.due)).all (· == 0)
#guard ((corporate.run [] { id := "nr", entity := .company, household := { id := "nr" }, company := { profit := 20000000, turnover := 200000000 }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("resident", Lean.Json.bool false)])] } []).map (·.due)) == [6000000]

-- X-81f99f41: NTA 2025 ss. 27(1), 27(6)(b)-(c), 56(b), 198 same-business prior-year loss of N63,999,924 against N64,000,000 assessable profit -> N76 total profit -> N22 CIT (4 % dev levy stays on N64,000,000 assessable profit = N2,560,000):
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "x81", year := 2026, entity := .company, household := { id := "x81", year := 2026 }, company := { profit := 64000000, turnover := 320000000 }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("lossBroughtForward", Lean.toJson (63999924 : Int))])] } []).map (·.due)) == [22, 2560000]
#guard ((corporate.run [] { id := "x81cap", year := 2026, entity := .company, household := { id := "x81cap", year := 2026 }, company := { profit := 64000000, turnover := 320000000 }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("lossBroughtForward", Lean.toJson (63999924 : Int)), ("lossSetAgainst", Lean.toJson (14000000 : Int))])] } []).map (·.due)) == [15000000, 2560000]


-- provenance: statute (NTA 2025 s. 201 small company: "gross turnover of N100,000,000 or less" and "total fixed assets not exceeding N250,000,000"; s. 57(2)(b) N50,000,000,000: notes are emitted exactly beyond these limits; 3 fixed notes otherwise)
#guard (unsupported { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 100000000, assets := 250000001 } }).length == 4
#guard (unsupported { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 100000000, assets := 250000000 } }).length == 3
#guard (unsupported { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 100000001, assets := 250000001 } }).length == 3
#guard (unsupported { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 50000000000 } }).length == 4
#guard (unsupported { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 49999999999 } }).length == 3

end NgGlobal.Y2026.Corporate
