import IdGlobal.Model
import IdGlobal.Y2026.Social
import IdGlobal.FamilyIds

/-!
# Indonesia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/id.json` (PP 20/2026 recital; DJP regulation catalogue Dec 2025 - Sep 2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/id_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (B) |
| 1200 CIT + WHT | unchanged (CIT A, WHT B) |
| 1100 final PPh (interest, dividends, shares, land) | unchanged (B) |
| 5111 PPN; 5121 cukai | unchanged (PPN B; cukai A: builder 6, research H7) |
| 2200 BPJS, 4400 BPHTB | unknown |
| 3000, 4200, 4300 | not levied (B) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace IdGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- 2026 evidence appended to the charges of the 5111/5121 family -/
def ppnEvidence26 : String :=
  "; 2026: UU PPN art. 7 and PMK 131/2024 (11/12 other value) not amended Dec 2025 - Sep 2026 (DJP catalogue; 2026 acts are DTP reliefs only): B"

def cukaiEvidence26 : String :=
  "; 2026: PMK 160/2023 (MMEA) and PMK 97/2024 (tobacco) unchanged: no CHT or MMEA tariff regulation after them in the DJBC regulation directory, 2025-26 excise items procedural only (reviewer H7): A"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "UU PPh art. 17 (1) (b) 22 %, art. 31E (A) and Pasal 26 (1) 20 % (B) unamended in 2026; PMK 112/2025 only sets treaty procedure; DJP regulation catalogue (every PP, PMK and PER Aug 2025 - 29 Sep 2026) and PP 20/2026 recital (UU PPh as last amended by UU 6/2023), reviewer D2"
  | "1100 PPh on non-exempt gift receipts" =>
    .same "UU PPh Pasal 4(1), 4(3)(a)(2) as amended by UU 7/2021: ordinary unrelated single-adult gifts are income; 2026 plan cites PP 20/2026 recital and DJP catalogue for no amendment (B); PMK 114/2025 recipient details unread (C)"
  | "1100 ordinary net asset gain" =>
    .same "UU PPh Pasal 4(1)(d), 17(1)(a) as amended by UU 7/2021; 2026 unchanged under PP 20/2026 recital and DJP regulation catalogue: ordinary net disposal gains remain in the scale when no typed final-tax disposal is given"
  | "1100 capital income (final/schedular)" =>
    .same "no PP or PMK on the final PPh for interest and dividends; DJP regulation catalogue (every PP, PMK and PER Aug 2025 - 29 Sep 2026) and PP 20/2026 recital (UU PPh as last amended by UU 6/2023), reviewer D2 (B)"
  | "1100 PPh final penjualan saham di bursa (0.1 %)" =>
    .same "no PP or PMK on the final PPh for listed-share sales; DJP regulation catalogue (every PP, PMK and PER Aug 2025 - 29 Sep 2026) and PP 20/2026 recital (UU PPh as last amended by UU 6/2023), reviewer D2 (B)"
  | "1100 PPh final diskonto obligasi (10 %)" =>
    .same "PP 91/2021 Pasal 2 (in force since 30 August 2021), read on the tax administration site in December 2026"
  | "1100 PPh final pengalihan tanah dan bangunan (2.5 %)" =>
    .same "no PP or PMK on the final PPh for land and building transfers; DJP regulation catalogue (every PP, PMK and PER Aug 2025 - 29 Sep 2026) and PP 20/2026 recital (UU PPh as last amended by UU 6/2023), reviewer D2 (B)"
  | "5111 PPN; 5121 cukai MMEA and tobacco" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Cukai" then cukaiEvidence26 else ppnEvidence26) } })
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "PMK 62/2025 and PMK 50/2026 (BTKI amendments) touch none of the model lines (reviewer H7, B)"
  | "4100 PBB-P2 (Jakarta) (reviewer Y3)" => .same "NEEDS25 (reviewer RW2): RW2: share of NJOP (art. 33(6) Perda 1/2024) fixed by Pergub DKI 17/2024 (30.5.2024): 40 % of NJOP after NJOPTKP for residential (hunian), 60 % for non-residential and vacant land; no later Pergub on the percentage found in the DDTC and JDIH Jakarta listings (grade B, text itself not read), so the same in 2025 and 2026. Principal relief: 2025 Kepgub 281/2025 (effective 8.4.2025): 100 % exemption of the principal for an individual with NIK, one object (the highest NJOP that qualifies), landed house NJOP up to Rp 2 bn, flat up to Rp 650 m; others 50 % reduction for objects whose 2024 SPPT was Rp 0; 2026 Kepgub 339/2026 (Okezone 9.5.2026): full principal exemption on the same two thresholds. Effective rate on a qualifying home is therefore nil in both years. (reviewer Y3)"
  | "2200 employer social contributions" =>
    .replace IdGlobal.Y2026.Social.families
  | "4100 PBB-P2 (Jakarta) flats in the middle band (reviewer K4)" => .same "NEEDS25 (reviewer RW2): RW2: share of NJOP (art. 33(6) Perda 1/2024) fixed by Pergub DKI 17/2024 (30.5.2024): 40 % of NJOP after NJOPTKP for residential (hunian), 60 % for non-residential and vacant land; no later Pergub on the percentage found in the DDTC and JDIH Jakarta listings (grade B, text itself not read), so the same in 2025 and 2026. Principal relief: 2025 Kepgub 281/2025 (effective 8.4.2025): 100 % exemption of the principal for an individual with NIK, one object (the highest NJOP that qualifies), landed house NJOP up to Rp 2 bn, flat up to Rp 650 m; others 50 % reduction for objects whose 2024 SPPT was Rp 0; 2026 Kepgub 339/2026 (Okezone 9.5.2026): full principal exemption on the same two thresholds. Effective rate on a qualifying home is therefore nil in both years. (reviewer K4)"
  | "4400 BPHTB (Jakarta)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "UU PPh art. 17 (1) (a) unamended (PP 20/2026 recital, A); PTKP (PMK 101/2016), biaya jabatan (PMK 168/2023), TER (PP 58/2023): no amending act in the DJP catalogue Dec 2025 - Sep 2026 (B); BPJS Kesehatan cap not re-read",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Not levied: no 2025-26 PP/PMK or law creates a payroll tax; DJP regulation catalogue (every PP, PMK and PER Aug 2025 - 29 Sep 2026) and PP 20/2026 recital (UU PPh as last amended by UU 6/2023), reviewer D2 (B)" },
               { oecd := .estate, why := "No separate inheritance or gift duty; only specified receipts are excluded from ordinary income by UU PPh Pasal 4(3)(a-b); PMK 114/2025 recipient details unread (C)" },
               { oecd := .wealth, why := "Not levied: no 2025-26 law or regulation creates a net wealth tax; DJP regulation catalogue (every PP, PMK and PER Aug 2025 - 29 Sep 2026) and PP 20/2026 recital (UU PPh as last amended by UU 6/2023), reviewer D2 (B)" }],
    notes := ["Indonesia 2026: kernel 2.10.0 dated model; family statuses in IdGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => IdGlobal.K4Attr9.notes26 g ++ IdGlobal.Y3Property9.notes26 g ++ IdGlobal.Transfers.unsupported args g ++ (IdGlobal.Y2026.Social.notes26 g) }

def model : GlobalModel := IdGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (IdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

def cukaiProbe : CanonGlobal :=
  match Lean.Json.parse r#"{"id":"t","year":2026,"household":{"id":"t","adults":[{"age":40}]},"consumption":[{"good":"cigarettes","amount":100000,"quantity":20000,"date":"2026-03-01"},{"good":"spirits","amount":500000,"quantity":1000,"abvBp":4000,"date":"2026-03-01"}]}"# with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

def cukaiDues (fs : List Family) : List Int :=
  ((fs.filter ((·.id == some IdGlobal.FamilyIds.fam5111Ppn5121CukaiMmeaAndTobacco))).flatMap (·.run [] cukaiProbe [])).filter (·.tax.startsWith "Cukai") |>.map (·.due)

-- 1 l of 40 % spirits (golongan C, Rp101 000) and 20 SKM golongan I sticks (20 x Rp1 231) on 1.3.2026: as in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cukaiDues model.families == [101000, 24620]
#guard cukaiDues model.families == cukaiDues IdGlobal.model.families
#guard (model.families.flatMap (·.run [] cukaiProbe [])).all fun ch => !ch.tax.startsWith "Cukai" || (ch.statute.splitOn "reviewer H7): A").length == 2

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 PPN; 5121 cukai MMEA and tobacco"].all fun n => (IdGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard IdGlobal.model.families.all fun f => (f.name == "1100 PPh final penjualan saham di bursa (0.1 %)") == (f.id == some IdGlobal.FamilyIds.fam1100PphFinalPenjualanSahamDiBursa01)
#guard model.families.all fun f => (f.name == "1100 PPh final penjualan saham di bursa (0.1 %)") == (f.id == some IdGlobal.FamilyIds.fam1100PphFinalPenjualanSahamDiBursa01)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard IdGlobal.model.families.all fun f => (f.name == "4100 PBB-P2 (Jakarta) (reviewer Y3)") == (f.id == some IdGlobal.FamilyIds.fam4100PbbP2JakartaAgentY3)
#guard model.families.all fun f => (f.name == "4100 PBB-P2 (Jakarta) (reviewer Y3)") == (f.id == some IdGlobal.FamilyIds.fam4100PbbP2JakartaAgentY3)
#guard IdGlobal.model.families.all fun f => (f.name == "5111 PPN; 5121 cukai MMEA and tobacco") == (f.id == some IdGlobal.FamilyIds.fam5111Ppn5121CukaiMmeaAndTobacco)
#guard model.families.all fun f => (f.name == "5111 PPN; 5121 cukai MMEA and tobacco") == (f.id == some IdGlobal.FamilyIds.fam5111Ppn5121CukaiMmeaAndTobacco)
end IdGlobal.Y2026

namespace IdGlobal
open TaxKernel TaxKernel.Global

/-- Indonesia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end IdGlobal
