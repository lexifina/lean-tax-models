import JoGlobal.Model
import JoGlobal.Y2026.Pit
import JoGlobal.Y2026.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Jordan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/jo.json` (ISTD consolidated Income Tax Law 34/2014 served 2026-11-20; SSC 2026 wage ceiling). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/jo_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: SSC ceiling 3,733 a month (employee share); arts. 9, 11 unchanged (B) | `Y2026.Pit` |
| 2200 employer | changed: ceiling 3,733 a month | `Y2026.Social` |
| 1200 income tax, national contribution | unchanged (B) |
| GST, work permits, land registration, customs | unknown |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace JoGlobal.Y2026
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
  | "1200 ضريبة الدخل والمساهمة الوطنية" =>
    .same "Income Tax Law 34/2014 art. 11 (b) rates and national contribution as in ISTD's consolidated text served 2026-11-20 (last amending law 38/2018); no amending income tax law of 2025-26 found (reviewer D; undated consolidation: B)"
  | "2200 social security (employer)" => .replace JoGlobal.Y2026.socialFamilies26
  | "5111 الضريبة العامة على المبيعات" =>
    .same "PwC Jordan (Last reviewed 5.7.2026; corporate significant developments: none in the past year) corporate other taxes: general sales tax 16 %; exempt goods include bread, small packed water, tea, sugar, gold, electricity. (Reviewer R13; builder B13, B)"
  | "4400 رسوم تسجيل الأراضي وضريبة بيع العقار" =>
    .same "PwC Jordan (Last reviewed 5.7.2026; corporate significant developments: none in the past year) corporate other taxes: transfer of property is taxed at an aggregate rate of 6 % (= registration fee 3 % on the buyer + real-estate sale tax 3 % on the seller of the 2025 model). (Reviewer R13; builder B13, B)"
  | "4100 ضريبة الأبنية والأراضي داخل مناطق البلديات (Law 11/1954) (reviewer F2)" => .same "NEEDS25 (reviewer R22): Buildings tax within municipal areas (Law 11/1954): Deloitte Jordan Highlights 2025 and 2026 (both updated January), same wording: 15 % of the estimated annual rental value. PwC 5.7.2026 adds that the municipality assesses it by location and size and, for buildings, by annual rental value. 2025 and 2026 equal. The land tax on vacant land and the art. 14 exemptions are outside these sources and not in the params. (reviewer F2)"
  | "3000 رسوم تصاريح العمل لغير الأردنيين" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | "5123 customs import duty (WTO IDB 2025)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Jordan 2026: kernel 2.10.0 dated model; family statuses in JoGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => JoGlobal.F2Property4.notes26 g ++ [] }

/-- Interest paid to related persons beyond the 3:1 limit (3 Dec 2026). Income Tax Law No. 34 of 2014 as amended
to Law 38 of 2018 (Income and Sales Tax Department, English consolidation held with the model's sources, read
3 Dec 2026) art. 6 (B) (2): deductible are «Interest and murabaha profits paid or accrued to related persons
provided that the amount that may be deducted does not exceed a percentage of three to one (3:1) of the total debt
to the paid in capital or to the average equity interest, whichever is greater. It is not permitted to deduct or
carry forward the interest or murabaha in excess of the permissible limit». The Arabic original was not reachable.
Inputs on the company: `relatedLoanInterest` (interest to related persons, already deducted in `profit`),
`relatedLoanPrincipal` (the debt to them) and `paidUpCapital` (the paid-in capital, or the average equity where
greater). The interest on the part of the debt above three times that capital is added back and bears the 20 %
income tax and the 1 % national contribution of an ordinary company; other sectors' rates are not told apart. -/
def joCompanyJson (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.null

def joInterestDisallowed (interest debt capital : Int) : Int :=
  if interest ≤ 0 || debt ≤ 0 then 0 else
  divR .down (interest * max 0 (debt - 3 * max 0 capital)) debt

def relatedInterest26 : Family :=
  { name := "1200 Income tax on related-party interest above the 3:1 limit (art. 6 (B) (2))", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let j := joCompanyJson g
      let add := joInterestDisallowed (TaxKernel.K.«relatedLoanInterest».int j) (TaxKernel.K.«relatedLoanPrincipal».int j) (TaxKernel.K.«paidUpCapital».int j)
      let due := divR .down (21 * add) 100
      if due ≤ 0 then [] else
      [flatCharge .cit "Income tax and national contribution on non-deductible related-party interest" due (base := add)
        (statute := "Income Tax Law 34/2014 art. 6 (B) (2): interest to related persons on debt above three times the paid-in capital is not deductible; 20 % income tax and 1 % national contribution")] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard joInterestDisallowed 54000 108000 0 == 54000
#guard joInterestDisallowed 54000 108000 18000 == 27000

def model : GlobalModel :=
  { JoGlobal.model.forYear plan with
    families := (JoGlobal.model.forYear plan).families ++ [relatedInterest26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (JoGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["3000 رسوم تصاريح العمل لغير الأردنيين", "5123 customs import duty (WTO IDB 2025)"].all fun n => (JoGlobal.model.families.filter (·.name == n)).length == 1
end JoGlobal.Y2026

namespace JoGlobal
open TaxKernel TaxKernel.Global

/-- Jordan with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end JoGlobal
