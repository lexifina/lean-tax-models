import NpGlobal.Model
import NpGlobal.Y2026.Dated
import NpGlobal.Y2026.Capital
import NpGlobal.Y2026.Consumption
import TaxKernel.Keys
import NpGlobal.FamilyIds

/-!
# Nepal: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/np.json`; key 2026 = income year 2082/83 (17 Jul 2025 - 16 Jul 2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/np_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (FY 2082/83 = consolidation to FA 2082, reviewer D) | was unknown (FY 2082/83 bands not settled in np.json) |
| 1200 corporate + withholding, 1100 capital income | unchanged (FY 2082/83) |
| 5111 VAT, 1100 share gains | unchanged to 2026-07-16, C after (dated) | `Y2026.Dated` |
| 2200 employer social contributions | 2025: prior s.25 unread; 2026: explicit participant/basic remuneration, 20% under s.25 |
| 5123 customs import duty | unknown |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace NpGlobal.Y2026
open TaxKernel TaxKernel.Global Lean


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

/-- Read Finance Act2083 art1(2)/56(16): immediate schedule substitution on publication.
Gazette first page Asar30,2083; current official IRD calendar lists Asar1 June15,
Shrawan1 July17, so publication is14July2026. Annual fiscal periods remain separate. -/
def exciseRules26 : List ExciseRule :=
  NpGlobal.Excise.rules.map fun r => { r with
    validFrom := if r.validFrom == some (TaxKernel.Global.CalDay.ymd 2026 7 17) then (some (TaxKernel.Global.CalDay.ymd 2026 7 14)) else r.validFrom
    validTo := if r.validTo == some (TaxKernel.Global.CalDay.ymd 2026 7 17) then (some (TaxKernel.Global.CalDay.ymd 2026 7 14)) else r.validTo
    statute := (r.statute.replace "from 17.7.2026; gazette scan, OCR" "from 14.7.2026; actual gazette images1/2/109/121 read and official IRD calendar").replace "17.7.2025-16.7.2026" "17.7.2025-13.7.2026; old2082 dates/rates retained, 2026 unverified" }

def exciseFamily26 : Family :=
  { exciseRuleFamily "Excise duty" exciseRules26 with
    run := fun _ g _ => (exciseRuleCharges exciseRules26 g).filter (0 < ·.base) ++ NpGlobal.Excise.grapeWineCharges g }


/-! FY 2082/83 (2026 key): Contribution Based Social Security Act 2074 ss. 4 and 7 and Social Security Scheme
Operation Procedure 2075 s. 25. Official SSF procedure, fifth-amendment consolidation approved 2081/09/10;
its cover says amendments four and five take effect on 2082 Baisakh 1, and p. 17 marks s. 25 as amended by
amendment four. Official PDF fetched 2026-11-26:
https://ssf.gov.np/images/news/17406520344566_Social%20Security%20Operation%20Procedure%202075%20with%205th%20ammendment.pdf
SHA256 861063f57916d1c614d78cc83374e74546610d641caa40a533a71cef2511fda1. Operative words, p. 17:
“रोजगारदाताले श्रमिकको आधारभूत पारिश्रमिकबाट ११ प्रतिशत रकम कट्टी गरी सो रकममा श्रमिकको आधारभूत पारिश्रमिकको
२० प्रतिशत रकम थप गरी कुल ३१ प्रतिशत रकम कोषमा जम्मा गर्नेछन्”. Act s. 4(1) begins “प्रत्येक सूचीकृत रोजगारदाताले”
and applies to each worker's contributory income; s. 2(छ) defines that base as basic remuneration before tax.
The flag npSSF supplies actual enrollment/participation; npBasicSalary1/2 supply each adult's annual basic pay.
No gross-pay default. 2025 key 2081/82 spans the pre-amendment text; that prior s. 25 has not been recovered,
so this correction is deliberately only for FY 2082/83. Partial-month proration, dated employment, and multiple
employers are not represented by these annual inputs.
-/
def basicSalary26 (c : HouseholdLine) (i : Nat) : Option Int :=
  match i with
  | 0 => c.int? "npBasicSalary1"
  | 1 => c.int? "npBasicSalary2"
  | _ => none

/-- FY 2082/83 (2026): Contribution-based Social Security Act 2074 ss. 2(छ), 4(1), 7(1), 19(1), 20(1), 9(4)
(official SSF PDF https://ssf.gov.np/list/act_regulation/contribution-based-social-security-act-2074,
SHA256 73bc8c4461cd94de6539b858cb81dd52b98a3b28c8aca8502c31cc2e9308bda8) and Social Security Scheme
Operation Procedure 2075 (5th amendment consolidation, effective 2082 Baisakh 1) s. 25 (p. 17:
"रोजगारदाताले श्रमिकको आधारभूत पारिश्रमिकबाट ११ प्रतिशत रकम कट्टी गरी सो रकममा श्रमिकको आधारभूत पारिश्रमिकको
२० प्रतिशत रकम थप गरी कुल ३१ प्रतिशत रकम कोषमा जम्मा गर्नेछन्").
Mandatory formal-sector SSF participation defaults to true for wage earners unless `npSSF = false` is stated.
Explicit `npBasicSalary1`/`npBasicSalary2` takes precedence (capped at wages), otherwise `npBasicShare` (exact
decimal in [0, 1]), otherwise stated wages are taken as basic remuneration. -/
def employerFamily26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company || !(g.household.bool? "npSSF").getD true then [] else
      let statuteRef := "Contribution-based Social Security Act 2074 ss. 2(छ), 4(1), 7, 19(1), 20(1); Social Security Scheme Operation Procedure 2075 s. 25; FY 2082/83"
      (g.household.adults.zipIdx.filterMap fun (a, k) =>
        if a.wages <= 0 then none else
        match basicSalary26 g.household k with
        | some basic =>
          if basic <= 0 then none else
          let base := min (pos basic) (pos a.wages)
          some (charge .sscEmployer "Social security fund employer contribution (20 % of basic remuneration)" base pos
            (fun b => divR .down (2000 * b) BP) (event := s!"adult {k + 1}") (level := .social)
            (bearer := .employer) (statute := statuteRef))
        | none =>
          match g.household.raw.getObjVal? TaxKernel.K.«npBasicShare».name with
          | .ok (.num share) =>
            let den : Int := (10 : Int) ^ share.exponent
            let num := min den (pos share.mantissa)
            let base := divR .down (pos a.wages * num) den
            if base <= 0 then none else
            some (charge .sscEmployer "Social security fund employer contribution (20 % of basic remuneration)" base pos
              (fun _ => divR .down (2000 * pos a.wages * num) (BP * den)) (event := s!"adult {k + 1}") (level := .social)
              (bearer := .employer) (statute := statuteRef))
          | _ =>
            some (charge .sscEmployer "Social security fund employer contribution (20 % of basic remuneration)" (pos a.wages) pos
              (fun b => divR .down (2000 * b) BP) (event := s!"adult {k + 1}") (level := .social)
              (bearer := .employer) (statute := statuteRef))) }

def employerCompanyProbe26 : CanonGlobal :=
  match parseGlobal (Lean.Json.mkObj
    [("id", toJson "NP employer company probe"), ("entity", toJson "company"),
     ("company", Lean.Json.mkObj [("employees", toJson (2 : Nat)), ("payroll", toJson (200000 : Int))])]) with
  | .ok g => g
  | .error _ => default

/-- Notes on SSF defaults and aggregate company payroll. -/
def employerNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company then
    if g.company.payroll > 0 || g.company.employees > 0 then
      ["Nepal employer social contributions are not computed for company payroll: per-worker SSF participation and basic remuneration are unavailable."]
    else []
  else if !(g.household.adults.any fun a => a.wages > 0) then [] else
  match g.household.bool? "npSSF" with
  | some false => []
  | flag =>
    let hasShare := match g.household.raw.getObjVal? TaxKernel.K.«npBasicShare».name with | .ok (.num _) => true | _ => false
    let missingBasic := !hasShare && g.household.adults.zipIdx.any (fun (a, k) => a.wages > 0 && (basicSalary26 g.household k).isNone)
    (if flag.isNone then
      ["Nepal SSF employer contributions (Act 2074 ss. 4(1), 7, 19(1), 20(1); Procedure 2075 s. 25) applied by default for wage earners (set household.npSSF = false if exempt or outside formal SSF)."]
     else []) ++
    (if missingBasic then
      ["Nepal SSF employer contributions: without household.npBasicSalary1/npBasicSalary2 or npBasicShare, stated wages are treated as basic remuneration."]
     else [])

def employerProbeFrom26 (id : String) (fields : List (String × Json)) : CanonGlobal :=
  let household := Lean.Json.mkObj
    ([("id", toJson id),
      ("adults", Lean.Json.arr #[Lean.Json.mkObj [("wages", toJson (100000 : Int))]])] ++ fields)
  match parseGlobal (Lean.Json.mkObj [("id", toJson id), ("household", household)]) with
  | .ok g => g
  | .error _ => default

def employerProbe26 (participating : Bool) (basic : Int) : CanonGlobal :=
  employerProbeFrom26 "NP employer contribution probe"
    [("npSSF", toJson participating), ("npBasicSalary1", toJson basic)]

def employerMissingBasicProbe26 : CanonGlobal :=
  employerProbeFrom26 "NP employer missing-basic probe" [("npSSF", toJson true)]

def employerMissingFlagProbe26 : CanonGlobal :=
  employerProbeFrom26 "NP employer missing-flag probe"
    [("npBasicSalary1", toJson (60000 : Int))]

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "FY 2082/83: ITA Schedule 1 s. 2 (1) 25 %, (2) 30 % and s. 88 non-resident rates as in the IRD consolidation to FA 2082 the 2025 build read (B)"
  | "1100 capital income (final/schedular)" =>
    .same "FY 2082/83: ITA s. 88 (1) final TDS as consolidated to FA 2082 (last amended FA 2080; B)"
  | "5111 Value added tax" => .replace [ConsumptionRead.family]
  | "1100 capital gains" => .replace [CapitalRead.family]
  | "5121 Excise duty" => .replace [exciseFamily26]
  | "2200 employer social contributions" => .replace [employerFamily26]
  | "5123 customs import duty (WTO IDB 2025)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (NpTax.country26.computeWith args c).toJson)
      "FY 2082/83: Income Tax Act 2058 consolidated to Finance Act 2082 (Schedule 1 para 1 bands, SST 1 % exemption for SSF contributors, ss. 8(2)(च), 12, 63, 88, 92) with mandatory formal-sector SSF default under Contribution-based Social Security Act 2074 ss. 2(छ), 4(1), 7, 19(1), 20(1) and Procedure 2075 ss. 19(1), 25 (effective 2082 Baisakh 1)",
    families := familyYear,
    absent := [],
    notes := ["Nepal 2026: kernel 2.10.0 dated model; family statuses in NpGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => NpGlobal.Y2026.notes26 g ++ employerNotes26 g ++ NpGlobal.Excise.unsupported g ++ CapitalRead.notes g ++ ConsumptionRead.notes g }

def model : GlobalModel := NpGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NpGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026
#guard employerFamily26.name == "2200 employer social contributions"
#guard (employerFamily26.run [] (employerProbe26 true 60000) []).map (·.due) == [12000]
#guard (employerNotes26 (employerProbe26 true 60000)).isEmpty
#guard (employerFamily26.run [] (employerProbe26 false 60000) []).isEmpty
#guard (employerNotes26 (employerProbe26 false 60000)).isEmpty
#guard (employerFamily26.run [] (employerProbe26 true 0) []).isEmpty
#guard (employerFamily26.run [] employerMissingBasicProbe26 []).map (·.due) == [20000]
#guard !(employerNotes26 employerMissingBasicProbe26).isEmpty
#guard (employerFamily26.run [] employerMissingFlagProbe26 []).map (·.due) == [12000]
#guard !(employerNotes26 employerMissingFlagProbe26).isEmpty
#guard (employerFamily26.run [] (employerProbeFrom26 "NP employer plain probe" []) []).map (·.due) == [20000]
#guard !(employerNotes26 employerCompanyProbe26).isEmpty

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duty (WTO IDB 2025)"].all fun n => (NpGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard NpGlobal.model.families.all fun f => (f.name == "5111 Value added tax") == (f.id == some NpGlobal.FamilyIds.fam5111ValueAddedTax)
#guard model.families.all fun f => (f.name == "5111 Value added tax") == (f.id == some NpGlobal.FamilyIds.fam5111ValueAddedTax)
end NpGlobal.Y2026

namespace NpGlobal
open TaxKernel TaxKernel.Global

/-- Nepal with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end NpGlobal
