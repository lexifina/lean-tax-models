import GrGlobal.Model
import GrGlobal.Y2026.PitLine
import GrGlobal.Y2026.Social

/-!
# Greece: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/gr.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/gr_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B) | 1.x already holds the 2026 scales (n. 5246/2025); year forced to 2026 |
| VAT, CIT | unchanged (B, TEDB) | |
| every other family | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace GrGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Φόρος προστιθέμενης αξίας" =>
    .same "TEDB VAT 2026: standard 24 %, reduced-rate categories identical to 2025 (research gr.json, secondary, B); excises (entry 2): TEDB EL versions for 2026 (alcohol 30.12.2025 and 30.6.2026, energy 24.2.2026 and 30.6.2026, tobacco 25.11.2025 and 30.6.2026) give on 1.1.2026 and 1.7.2026 the modelled 1.7.2025 rates: unleaded petrol 700 EUR/1000 l, gas oil propellant 410, cigarettes 82,5 EUR per 1 000 + 26 % (minimum 117,5), ethyl alcohol 2 450 EUR/hl pure alcohol, beer 5 EUR per hl/degree Plato, still wine 0 (reviewer R7; builder B8, B)"
  | "1200 Φόρος εισοδήματος νομικών προσώπων" =>
    .same "TEDB CIT 2026 (modified 2026-01-30): rate section identical to 2025, 22 % (research gr.json, secondary, B)"
  | "1100 Φόρος υπεραξίας από μεταβίβαση μετοχών" =>
    .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with event := (if ch.event == "disposals 2025" then "disposals 2026" else ch.event), statute := ch.statute ++ "; 2026: ΚΦΕ art. 42 rate provisions untouched, values as read for 2025 (ΦΕΚ Α full-text search 2025-26, every issue naming the act read; errata reviewer L3 gr 0, B)" } })
  | "1200 Παρακράτηση φόρου (ΚΦΕ άρθρο 64) (pass 8)" =>
    .same "ΚΦΕ art. 64 amended 2025-26 only by ν. 5193/2025 art. 25 (5 % on listed corporate bond interest of residents from 11.4.2025, not a separate input); other rates as read for 2025 (ΦΕΚ Α full-text search 2025-26, every issue naming the act read; errata reviewer L3 gr 4, B)"
  | "4400 Φόρος Πώλησης μετοχών" =>
    .same "ν.2579/1998 art.9(2), ν.4799/2021 art.112 and ν.5073/2023 arts.50,59(9): non-indexed1‰ sale-proceeds rate from January2024 settlements, retained in2025/2026; Greek listing and special-exemption facts required as modelled"
  | "4400 Φόρος μεταβίβασης ακινήτων (ΦΜΑ)" =>
    .same "ΦΜΑ now Κ.Φ.Π. art. 27 (ν. 5219/2025, ΦΕΚ Α 130/18.7.2025, codifying ν. 1587/1950) at the same rate; the 15 % rate for non-EU buyers applies only from 1.7.2027 (ΦΕΚ Α full-text search 2025-26, every issue naming the act read; errata reviewer L3 gr 7, A)"
  | "4100 ΕΝ.Φ.Ι.Α. φυσικών προσώπων (pass 17, kernel 2.7.0 ZoneTax)" =>
    .same "ΕΝΦΙΑ scale as for 2025; ν. 5246/2025: 50 % reduction for main residences in small settlements in 2026 not applied (settlement size not in the input; listed in unsupported) (ΦΕΚ Α full-text search 2025-26, every issue naming the act read; errata reviewer L3 gr 8, changed A, model B)"
  | "4300 Φόρος κληρονομιών και δωρεών" =>
    .same "codified in Κ.Φ.Π. arts 53-115 (ν. 5219/2025, replacing ν. 2961/2001) without a change of the scales; values as read for 2025 (ΦΕΚ Α full-text search 2025-26, every issue naming the act read; errata reviewer L3 gr 10, B)"
  | "2200/3000 employer contributions" => .replace GrGlobal.Y2026.Social.families
  | "5200 Τέλη κυκλοφορίας (annual road tax) (reviewer F2)" => .same "TEDB 838 version of 1.1.2026 identical to that of 1.7.2025 (reviewer R22, B) (reviewer F2)"
  | "4400 Τέλος μεταβίβασης οχήματος" => .same "Ν. 2873/2000 άρθρο 27: amounts unchanged (mitos.gov.gr, updated 10.11.2026)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "KFE art. 15 par. 1 scale 9/20/26/34/39/44 % and art. 40 par. 4 rent scale 15/25/35/45 % from tax year 2026 (n. 5246/2025 arts. 3, 8), as in the official codification of 06.04.2026 already encoded in the 1.x (research gr.json pit, TEDB secondary; A for the text); EFKA rates, art. 16 reduction and child benefit 2026 not re-read (1.x 2025 values): B; EFKA employee ceiling 2026 7 761,94 a month (ΦΕΚ Β' 318/2026, A) in the 1.x copy GrGlobal/Y2026/Pit (y2026/build/bB3/gr_patch26.py; builder B3)",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (none added or removed), so the 2025 heading-6000 reading (and its grade) carries over; not modelled. (builder B13)" }],
    notes := ["Greece 2026: kernel 2.10.0 dated model; family statuses in GrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    -- Carry retained family unsupported notes onto 2026 (ΚΦΕ ν. 4172/2013 arts. 42(1)(β), 49(1)-(7); ν. 5219/2025 arts. 11(Α)(1), 27; ν. 5177/2025 arts. 78, 92)
    unsupported := fun args g => GrGlobal.Consumption.unsupported args g ++ GrGlobal.Corporate.unsupported args g ++ GrGlobal.Capital.unsupported args g ++ GrGlobal.Property.unsupported args g ++ GrGlobal.Other.unsupported args g ++ GrGlobal.F2Vehicles5.notes26 g ++ (if g.assets.any (·.kind.isRealEstate) then ["4100 ΕΝΦΙΑ 2026: the 50 % reduction for main residences in small settlements (ν. 5246/2025) not applied (settlement size not in the input)"] else []) ++ GrGlobal.Wealth.transferUnsupported g ++ GrGlobal.Y2026.Social.unsupported args g }

def model : GlobalModel := GrGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1100 Φόρος υπεραξίας από μεταβίβαση μετοχών"].all fun n => (GrGlobal.model.families.filter (·.name == n)).length == 1
end GrGlobal.Y2026

namespace GrGlobal
open TaxKernel TaxKernel.Global

/-- Greece with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end GrGlobal
