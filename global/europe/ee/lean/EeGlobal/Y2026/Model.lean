import EeGlobal.Model
import TaxKernel.Global2
import EeGlobal.Y2026.PitLine
import EeGlobal.Y2026.Consumption
import EeGlobal.Y2026.Other

/-!
# Estonia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ee.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ee_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (flat 8 400 exemption, A) | Y2026/PitLine.lean |
| VAT | 24 % all year (B) | Y2026/Consumption.lean |
| alcohol, cigarettes | changed (TEDB 1.7.2026, B) | Y2026/Consumption.lean |
| fuels | C | |
| CIT, employer SSC | unchanged (B) | |
| others | unknown | |
-/

namespace EeGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Tulumaks (jaotatud kasum)" =>
    .same "TuMS § 50 (1): 22/78 on distributed profit; TEDB CIT EE situation 2026 unchanged (the planned 24 % never entered into force, as the 1.x model reads RT I 08.07.2025, 1) (B)"
  | "2200/3000 employer contributions" =>
    .same "Sotsiaalmaksuseadus (`rt_sms_130122025034.xml`) §§ 2 (2)-(4), 2^1, 7 (33 %), 8 (1) and 2026. aasta riigieelarve seadus (`rt_res2026_118122025022.xml`) § 2 (6) (kuumäär 886 EUR/mo, 10 632 EUR/yr -> 3 508,56 -> 3 509 EUR); TKindlS §§ 40-42 (0,8 %); MKS § 97 & TKindlS § 42 (3) (.halfUp to whole EUR) (A)"
  | "5111 käibemaks (two rate periods)" => .replace EeGlobal.Y2026.Consumption.families
  | "5200 Mootorsõidukimaks" => .replace EeGlobal.Y2026.Other.families
  | "1200 kinnipeetav tulumaks on payments abroad (pass 7)" => .same "TMS § 4 (1) stays 22 % in 2026 (the 24 % of 645 SE cancelled by 734 SE, in force 28.12.2025); the 2025-26 TMS amendments (734, 787, 994 SE; 795 SE from 2027) do not touch §§ 15 (3), 29, 41, 43 (errata reviewer L ee 0, 5)"
  | "1100 Tulumaks kasult vara võõrandamisest" => .same "TMS § 4 (1) stays 22 % in 2026 (the 24 % of 645 SE cancelled by 734 SE, in force 28.12.2025); the 2025-26 TMS amendments (734, 787, 994 SE; 795 SE from 2027) do not touch §§ 15 (3), 29, 41, 43 (errata reviewer L ee 0, 5)"
  | "4100 Maamaks (land tax) (local rate input, framework pass)" =>
    .same "Maamaksuseadus (`rt_maams_130062024005.xml`, in force 1.1.2026) § 5 lg 1: municipal land-tax envelope 0,1-2,0 % (elamumaa 0,1-1,0 %, muu maatulundusmaa 0,1-0,5 %, muu maa 0,1-2,0 %), unchanged from 2025 (A)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "TuMS § 23 (1) redaction 118122025017 (in force 1. 1. 2026): maksuvaba tulu 8 400 eurot, § 23 (2)-(5) repealed; rate 22 % (A); the 1.x line with the year forced to 2026",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (none added or removed; taxIds 207, 208, 762), so the 2025 heading-6000 reading (and its grade) carries ove ... (builder B13)" }, { oecd := .transactions, why := "\"There are no transfer taxes in Estonia\"; state and notary fees only (PwC corporate other taxes 29.5.2026). (builder B13)" }, { oecd := .wealth, why := "Maksukorralduse seadus § 3 (2) with § 4 (2) ('ainult seadustega ettenähtud riiklikke ja kohalikke makse'); kohalike maksude seadus § 5: \"Riiklikud maksud on: tulumaks; sotsiaalmaks; maamaks; hasartmängumaks; käibemaks; tollimaks; aktsiisid; raskeveokimaks; ettevõtlustulu maks; mootorsõidukimaks.\" (europe/ee/law/mks_wb20250804.txt (RT via Internet Archive 2025-08-04); 2026: estonia-law riigikogu/seadused/2024/15-512-se.md § 22, 2025/15-645-se.md § 2; other 2025-26 MKS amending acts touch no § 3; research reviewer G A, 2026)" },
               { oecd := .estate, why := "Maksukorralduse seadus § 3 (2) with § 4 (2) ('ainult seadustega ettenähtud riiklikke ja kohalikke makse'); kohalike maksude seadus § 5: \"Riiklikud maksud on: tulumaks; sotsiaalmaks; maamaks; hasartmängumaks; käibemaks; tollimaks; aktsiisid; raskeveokimaks; ettevõtlustulu maks; mootorsõidukimaks.\" (europe/ee/law/mks_wb20250804.txt (RT via Internet Archive 2025-08-04); 2026: estonia-law riigikogu/seadused/2024/15-512-se.md § 22, 2025/15-645-se.md § 2; other 2025-26 MKS amending acts touch no § 3; research reviewer G A, 2026)" }],
    notes := ["Estonia 2026: kernel 2.10.0 dated model; family statuses in EeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => EeGlobal.Social.unsupported args g ++ EeGlobal.Corporate.unsupported args g ++ EeGlobal.Capital.unsupported args g ++ EeGlobal.Property.unsupported args g ++ EeGlobal.Other.mvtNotes (EeGlobal.Y2026.Other.prep26 g) ++ EeGlobal.Y2026.Consumption.unsupported args g }

def model : GlobalModel := EeGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (EeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end EeGlobal.Y2026

namespace EeGlobal
open TaxKernel TaxKernel.Global

/-- Estonia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end EeGlobal
