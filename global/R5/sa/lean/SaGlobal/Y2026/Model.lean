import SaGlobal.Model
import SaGlobal.Y2026.Consumption
import SaGlobal.Y2026.Social
import SaGlobal.Y2026.Customs
import SaGlobal.Y2026.Benefits
import TaxKernel.Global2.Benefits

/-!
# Saudi Arabia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/sa.json` (ZATCA Excise Implementing Regulations 2026 text, resolution 25-06-06). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sa_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (B) |
| 5111 VAT | unchanged (B; kept in the replaced family) |
| 5121 excise | changed: sweetened drinks per litre by sugar (A) | `Y2026.Consumption` |
| 2200 GOSI | changed: new entrants 9.5 % / 10 % (A) | `Y2026.Social` |
| 1200 income tax + WHT, zakat, 4400 RETT | unchanged (B) |
| 4100 white land, 5123 customs, expat levy | unknown |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace SaGlobal.Y2026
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
  | "1200 ضريبة الدخل" =>
    .same "Income Tax Law arts. 7, 21 (20 %) and art. 68 (withholding) identical in the BOE capture of 15.02.2026; laws.boe.gov.sa unreachable from the build server; latest an archived copy compared word by word with the 2025 copy (reviewer D2) (B)"
  | "1200 الزكاة" =>
    .same "Zakat Collection Law identical in the BOE capture of 15.02.2026; laws.boe.gov.sa unreachable from the build server; latest an archived copy compared word by word with the 2025 copy (reviewer D2) (B)"
  | "4400 ضريبة التصرفات العقارية" =>
    .same "RETT Law arts. 2-3 (5 %) identical in the BOE capture of 14.01.2026; laws.boe.gov.sa unreachable from the build server; latest an archived copy compared word by word with the 2025 copy (reviewer D2) (B)"
  | "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية" => .replace SaGlobal.Y2026.consumptionFamilies26
  | "2200 GOSI employer contributions" => .replace SaGlobal.Y2026.socialFamilies26
  | "5123 customs import duty (WTO IDB 2025)" => .replace [SaGlobal.Y2026.customs26]
  | "4100 رسوم الأراضي البيضاء" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Law 1421H annuities 9 %, SANED 0.75 %, ceiling SAR 45,000 a month: no change found (BOE capture of the 1421H law 07.08.2025; reviewer D2, B); new entrants (Law 1445H) pay 10 % from July 2026, not in the 1.x (as in 2025)",
    families := familyYear,
    absent := [],
    notes := ["Saudi Arabia 2026: kernel 2.10.0 dated model; family statuses in SaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => SaGlobal.Y2026.unsupported26 g ++ SaGlobal.Y2026.socialUnsupported26 g ++ SaGlobal.Y2026.customsUnsupported26 g }

/-- A natural person's activity (2026).
* Saudi (accounting basis): Implementing Regulations for Zakat Collection 1445 H (Ministerial Resolution No. 1007
  of 19/08/1445 H, uqn.gov.sa/details?p=24722 and consolidated zatca.gov.sa ZakatRegulation_1445.pdf, in force for
  financial years starting on or after 1 Jan 2024):
  - art. 3(1): resident Saudi natural person carrying on an activity under a licence in the Kingdom.
  - art. 15(1): «تكون نسبة الزكاة اثنين ونصف في المئة (2.5%) من الوعاء الزكوي للسنة الهجرية.»
  - art. 15(2): «إذا كان العام الزكوي لمكلف الحسابات يختلف عن السنة الهجرية فيكون حساب الزكاة بالأيام الفعلية، وذلك
    بقسمة نسبة الزكاة على عدد أيام السنة الهجرية مضروبة في عدد الأيام الفعلية للعام الزكوي لمكلف الحسابات، وفق
    المعادلة الآتية: نسبة الزكاة = (2.5% ÷ عدد أيام السنة الهجرية) × عدد أيام السنة المالية للمكلف».
    For the 2026 Gregorian calendar year (365 days, non-leap) and standard 354-day Hijri year (arts. 15(3)-(4), 85),
    the rate is `(2.5% / 354) * 365` (~2.5777%).
  - art. 27(2)(b): «إذا كان صافي الربح المعدل للمكلف أقل من مجموع الأصول غير المحسومة مضافاً إليها الفرق بين صافي
    الربح المعدل وصافي الربح الدفتري؛ فيكون الوعاء الزكوي لمكلف الحسابات هو صافي الربح المعدل.»
    `selfEmployment` supplies only adjusted net profit, which is the art. 27(2)(b) minimum zakat base (the full
    arts. 21-26 balance-sheet additions and deductions are not modelled).
* Saudi (estimated basis, `simplifiedRegime` true with `businessRevenue`): art. 84 carves out estimated-basis payers
  from art. 15 («استثناءً من المادة (الخامسة عشرة) من اللائحة، تحسب نسبة زكاة مكلف التقديري (2.5%) من الوعاء الزكوي
  الخاص به»), with art. 89(1) base «(المبيعات ÷ 8) + (المبيعات × 15%)» and art. 86 minimum SAR 500.
* Non-Saudi resident: Income Tax Law art. 2(b) «الشخص الطبيعي المقيم غير السعودي الذي يمارس النشاط في المملكة» and
  art. 7(a) «سعر الضريبة على الوعاء الضريبي هو عشرون بالمائة (20%)».
A GCC national's activity is not computed. -/
def zakatOnProfit (profit : Int) : Int := divR .down (250 * 365 * pos profit) (BP * 354)
def zakatEstimated (sales : Int) : Int := max 500 (divR .down (250 * (divR .down (pos sales) 8 + divR .down (15 * pos sales) 100)) BP)
def activityTax (profit : Int) : Int := divR .down (2000 * pos profit) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard zakatOnProfit 150000 == 3866 ∧ zakatOnProfit 1080000 == 27838 ∧ zakatEstimated 400000 == 2750 ∧ zakatEstimated 10000 == 500 ∧ activityTax 150000 == 30000

def activityFamily26 : Family :=
  { name := "1100 Zakat or income tax on a natural person's activity", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let nat := SaTax.nationality g.household
      let adultsJ := ((g.household.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let j := adultsJ.getD i Lean.Json.null
        let sales := (j.getObjValAs? Int "businessRevenue").toOption.getD 0
        let estimated := (j.getObjValAs? Bool "simplifiedRegime").toOption.getD false && decide (sales > 0)
        if a.selfEmployment ≤ 0 && !estimated then none
        else if nat == "national" then
          if estimated then
            some (charge .pit "Zakat on a natural person's activity (estimated basis)" sales pos zakatEstimated
              (event := s!"adult {i + 1}") (level := .central)
              (statute := "Implementing Regulations for Zakat Collection 1445 H arts. 84, 86, 89(1): 2.5 % of (sales / 8 + 15 % of sales), at least SAR 500"))
          else
            some (charge .pit "Zakat on a natural person's activity" a.selfEmployment pos zakatOnProfit
              (event := s!"adult {i + 1}") (level := .central)
              (statute := "Implementing Regulations for Zakat Collection 1445 H arts. 3(1), 15(1)-(2), 27(2)(b): Gregorian 365-day year rate (2.5 % / 354) * 365 on the zakat base, taken at its art. 27(2)(b) minimum, the adjusted net profit"))
        else if nat == "gcc" then none
        else
          some (charge .pit "Income tax on a non-Saudi resident's activity" a.selfEmployment pos activityTax
            (event := s!"adult {i + 1}") (level := .central)
            (statute := "Income Tax Law (Royal Decree M/1 of 1425 H) arts. 2(b), 7(a): 20 % of the tax base of a resident non-Saudi natural person carrying on an activity")) }

def model : GlobalModel :=
  ({ SaGlobal.model.forYear plan with
    families := (SaGlobal.model.forYear plan).families ++ [activityFamily26] }).withBenefits SaGlobal.Y2026.benefitRules26

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["4100 رسوم الأراضي البيضاء"].all fun n => (SaGlobal.model.families.filter (·.name == n)).length == 1
end SaGlobal.Y2026

namespace SaGlobal
open TaxKernel TaxKernel.Global

/-- Saudi Arabia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SaGlobal
