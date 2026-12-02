import SaGlobal.Model
import SaGlobal.Y2026.Consumption
import SaGlobal.Y2026.Social
import SaGlobal.Y2026.Customs

/-!
# Saudi Arabia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged |
| 5111 VAT | unchanged (kept in the replaced family) |
| 5121 excise | changed: sweetened drinks per litre by sugar (A) | `Y2026.Consumption` |
| 2200 GOSI | changed: new entrants 9.5 % / 10 % (A) | `Y2026.Social` |
| 1200 income tax + WHT, zakat, 4400 RETT | unchanged |
| 4100 white land, 5123 customs, expat levy | unknown |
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
    .same "Income Tax Law arts. 7, 21 (20 %) and art. 68 (withholding) identical in the BOE capture of 15.02.2026; latest archived copy compared word by word with the 2025 copy"
  | "1200 الزكاة" =>
    .same "Zakat Collection Law identical in the BOE capture of 15.02.2026; latest archived copy compared word by word with the 2025 copy"
  | "4400 ضريبة التصرفات العقارية" =>
    .same "RETT Law arts. 2-3 (5 %) identical in the BOE capture of 14.01.2026; latest archived copy compared word by word with the 2025 copy"
  | "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية" => .replace SaGlobal.Y2026.consumptionFamilies26
  | "2200 GOSI employer contributions" => .replace SaGlobal.Y2026.socialFamilies26
  | "5123 customs import duty (WTO IDB 2025)" => .replace [SaGlobal.Y2026.customs26]
  | "4100 رسوم الأراضي البيضاء" => .replace ((SaGlobal.model.families.filter (·.name == "4100 رسوم الأراضي البيضاء")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Law 1421H annuities 9 %, SANED 0.75 %, ceiling SAR 45,000 a month: no change found (BOE capture of the 1421H law 07.08.2025); new entrants (Law 1445H) pay 10 % from July 2026, not in the 1.x (as in 2025)",
    families := familyYear,
    absent := [],
    notes := ["Saudi Arabia 2026: kernel 2.10.0 dated model; family statuses in SaGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => SaGlobal.Y2026.unsupported26 g ++ SaGlobal.Y2026.socialUnsupported26 g ++ SaGlobal.Y2026.customsUnsupported26 g }

/-- A natural person's activity (2 Dec 2026).
* Saudi: Implementing Regulations for Zakat Collection 1445 H (Minister of Finance Decision 1007 of 19/08/1445 H,
  zatca.gov.sa English text) art. 3(1): subject is a «Resident Saudi person, who practices an Activity under a license
  within the Kingdom»; art. 15(1): «Zakat shall be levied at (2.5%) of Zakat Base for Hijri year»; art. 27(2)(b): where
  the base of a payer holding accounts falls below the adjusted net profit, «the Zakat base for the Zakat Payer shall
  be the amended net profit». `selfEmployment` is that net profit, and the base is taken at this minimum (the equity
  and asset items of arts. 21-26 are not stated). A payer assessed on the estimated basis (`simplifiedRegime` true with
  `businessRevenue`): art. 89(1) base «(Sales ÷ 8) + (sales × 15%)», art. 84 2.5 % of it, art. 86 «The minimum Zakat
  of ZP-AA shall be (SAR 500)».
* Non-Saudi resident: Income Tax Law art. 2(b) «الشخص الطبيعي المقيم غير السعودي الذي يمارس النشاط في المملكة» and
  art. 7(a) «سعر الضريبة على الوعاء الضريبي هو عشرون بالمائة (20%)».
A GCC national's activity is not computed. -/
def zakatOnProfit (profit : Int) : Int := divR .down (250 * pos profit) BP
def zakatEstimated (sales : Int) : Int := max 500 (divR .down (250 * (divR .down (pos sales) 8 + divR .down (15 * pos sales) 100)) BP)
def activityTax (profit : Int) : Int := divR .down (2000 * pos profit) BP

#guard zakatOnProfit 150000 == 3750 ∧ zakatEstimated 400000 == 2750 ∧ zakatEstimated 10000 == 500 ∧ activityTax 150000 == 30000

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
              (statute := "Implementing Regulations for Zakat Collection 1445 H arts. 3(1), 15(1), 27(2)(b): 2.5 % of the zakat base, taken at its minimum, the adjusted net profit"))
        else if nat == "gcc" then none
        else
          some (charge .pit "Income tax on a non-Saudi resident's activity" a.selfEmployment pos activityTax
            (event := s!"adult {i + 1}") (level := .central)
            (statute := "Income Tax Law (Royal Decree M/1 of 1425 H) arts. 2(b), 7(a): 20 % of the tax base of a resident non-Saudi natural person carrying on an activity")) }

def model : GlobalModel :=
  { SaGlobal.model.forYear plan with
    families := (SaGlobal.model.forYear plan).families ++ [activityFamily26] }

#guard (SaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end SaGlobal.Y2026

namespace SaGlobal
open TaxKernel TaxKernel.Global

/-- Saudi Arabia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end SaGlobal
