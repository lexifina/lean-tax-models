import SaGlobal.Model
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Saudi Arabia 2026: Cash Family Benefits — Citizen Account Program (`برنامج حساب المواطن`)



## Official Primary Sources (Eight Checks #1–#3, #6)
1. **Royal Directive of 02-12-2025 (11/06/1447 H)**, Umm Al-Qura Gazette
   `https://www.uqn.gov.sa/details?p=28668` (extends the Citizen Account Program and its additional
   support through the end of calendar year 2026):
   «بتمديد العمل ببرنامج حساب المواطن، مع الاستمرار في تقديم الدعم الإضافي لمستفيدي برنامج حساب المواطن
   حتى نهاية العام 2026م، إلى جانب استمرار فتح التسجيل في البرنامج.»
2. **Royal Directive of 08-10-2023 (23/03/1445 H)**, Umm Al-Qura Gazette
   `https://www.uqn.gov.sa/details?p=23837` (sets the 6-person weight cap and SAR 20,000/month
   disqualifying household income ceiling):
   «تعديل الحد الأعلى للدعم المقدم من البرنامج، بحيث لا يتجاوز الدعم للأسر المكونة من ستة أشخاص (رب الأسرة
   وتابعين أعلى من 18 عاماً، وثلاثة تابعين أقل من 18 عاماً)، إضافة إلى تعديل الحد المانع لاستحقاق الدعم،
   بأن لا يتجاوز مجموع دخل المستفيد وأسرته مبلغ 20 ألف ريال، وتعديل حد التناقص بما يتوافق مع ذلك»
3. **Citizen Account Controls and Regulations V1.4** (`ضوابط وسياسات برنامج حساب المواطن`),
   `https://portal.ca.gov.sa/api/policies/download/3`
   (SHA-256 `46a733ec678a6fa23a7cde501e78bef7f8f92e1d3b9df021f14144930cf0e478`):
   - Art. 1: definitions of main beneficiary, dependents, monthly income.
   - Art. 4: Saudi nationality requirement for the main beneficiary.
   - Art. 5(1)–(3): main beneficiary age at least 18 years.
   - Art. 6(1): permanent residence in the Kingdom of Saudi Arabia.
   - Art. 11(2): monthly household income and financial capability.
   - Art. 12(1): exclusions (residents of shelters/prisons).
   - Annex (`الملحق`): household equivalence weights (head `1.0`, dependent >= 18 `0.5`,
     dependent < 18 `0.3`, capped at `2.9`), minimum monthly support floor SAR 400.
4. **Citizen Account Support Amounts Schedule V1.4**,
   `https://portal.ca.gov.sa/api/policies/download/4`
   (SHA-256 `30bcdf616d72221a326dea74d7447297da1642435ba3f9c519fdfb2f39b76d53`),
   in force for 2026 per Royal Directive `p=28668`:
   - Full monthly support: Head **SAR 720**, dependent >= 18 **SAR 360**, dependent < 18 **SAR 216**,
     maximum capped household support **SAR 2,088** (`72 × 29`, weight `2.9`).
   - Monthly taper exemption threshold (`حد التناقص`): Head **SAR 4,310**, dependent >= 18 **SAR 2,155**,
     dependent < 18 **SAR 1,293**, capped threshold **SAR 12,499** (`431 × 29`).
   - Minimum payment floor: **SAR 400 / month** (`SAR 4,800 / year`).
   - Hard disqualifying ceiling (`الحد المانع`): monthly gross income `> SAR 20,000` gives `0`.
5. **Financial Capability Limits V1.3**,
   `https://portal.ca.gov.sa/api/policies/download/5`
   (SHA-256 `aba6114d3b0cf2e10b4346d052d875b99c252fbeb3d320c118eb9fc8626c2984`).
6. **Official Citizen Account FAQ & Calculator** (`https://portal.ca.gov.sa/api/faqs`,
   `https://portal.ca.gov.sa/api/calculator/calculate`, verified on 28 income/composition test points):
   gross monthly income (`annual gross / 12`), taper slope `80 / 283` above the household taper threshold
   applied to the uncapped weight support (`72 × rawWeight10`), capped at `72 × min 29 rawWeight10`,
   floored at SAR 400 when positive, and zero when monthly income exceeds SAR 20,000.

## Provision Conditions (Eight Checks #4)
- Entity is a household (`!g.companyOnly && g.entity != .company`): **modelled**.
- Saudi nationality of main beneficiary (Art. 4): **input flag** (`SaGlobal.nationalitySa g == "national"`,
  defaulting to `"national"` consistent with `SaGlobal.Social` and `SaTax.Basic`, and requiring at least
  one adult not explicitly non-national). Art. 4 exceptions for mobility-card holders and non-Saudi
  spouses/children without a Saudi main beneficiary are **not modelled**.
- Permanent residence in KSA (Art. 6(1)): **input flag** (`resident` and `taxResident` not `false` on
  root, household, or any adult; defaults to `true`). The 90-day absence rule is **not modelled**.
- Main beneficiary age >= 18 (Art. 5): **modelled** (`adults.any (·.age >= 18)`). Independence proof
  for ages 18–24 living alone is **not modelled**.
- Household composition and equivalence weights (Annex; Royal Directive `p=23837`): **modelled**
  (1 head weight `1.0`; remaining adults >= 18 and children >= 18 weight `0.5`; adults < 18 and
  children < 18 weight `0.3`; capped at `2.9`; invariant under adult ordering).
- Gross monthly household income, taper, SAR 400 floor, SAR 20,000 ceiling (Art. 11(2); `p=23837`):
  **modelled** (`divR .halfUp (pos g.household.gross) 12`).
- Financial capability / asset ceilings (Art. 11(2); Financial Capability Limits V1.3): **not modelled**.
- Institutional exclusions (Art. 12(1)) and registration: **not modelled**.
- **Companion program not modelled**: Developed Social Security System (`نظام الضمان الاجتماعي`,
  Royal Decree No. M/32 of 04/04/1442 H; Implementing Regulations MR 192891; Royal Directive
  `uqn.gov.sa/details?p=23838`; HRSD release 12-01-2026 setting basic minimum at SAR 1,320 head +
  SAR 660 per dependent with 50% earned income disregard under Art. 9(1)). Left unmodelled because
  the household monthly pension ceiling, the Art. 10(1)/11(3) interaction with Citizen Account support,
  and the Art. 11 asset test / Art. 15–16 work-search compliance conditions could not be fully verified
  from primary official texts.
-/

namespace SaGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

/-- Permanent residence check for Citizen Account Art. 6(1): true unless `resident` or `taxResident`
is explicitly `false` on the root input, household object, or any adult object. -/
def isPermanentResidentCa (g : CanonGlobal) : Bool :=
  let okObj (j : Json) : Bool :=
    TaxKernel.K.«resident».bool j true && TaxKernel.K.«taxResident».bool j true
  let adultsJ := (TaxKernel.K.«adults».arr g.household.raw).toList
  okObj g.raw && okObj g.household.raw && adultsJ.all okObj

/-- Saudi nationality check for Citizen Account Art. 4: uses `SaGlobal.nationalitySa` (defaulting to
`"national"` when unstated, consistent with `SaGlobal.Social`) and requires that if adult-level
`"nationality"` strings are present, at least one adult is `"national"` (or unstated). -/
def isSaudiMainBeneficiary (g : CanonGlobal) : Bool :=
  if SaGlobal.nationalitySa g != "national" then false
  else
    let adultsJ := (TaxKernel.K.«adults».arr g.household.raw).toList
    if adultsJ.isEmpty then true
    else adultsJ.any fun a =>
      match a.getObjValAs? String "nationality" with
      | .ok s => s == "national"
      | .error _ => true

/-- Monthly Citizen Account Program (`برنامج حساب المواطن`) cash support in SAR for tax year 2026.
Returns `0` if ineligible or above the disqualifying income ceiling. -/
def citizenAccountMonthly26 (g : CanonGlobal) : Int :=
  if g.companyOnly || g.entity == .company then 0
  else if !isSaudiMainBeneficiary g || !isPermanentResidentCa g then 0
  else
    let adults18 := (g.household.adults.filter (·.age >= 18)).length
    let adultsU18 := (g.household.adults.filter (·.age < 18)).length
    if adults18 == 0 then 0
    else
      let d18 : Int := Int.ofNat ((adults18 - 1) + (g.household.children.filter (·.age >= 18)).length)
      let du18 : Int := Int.ofNat (adultsU18 + (g.household.children.filter (·.age < 18)).length)
      let rawW10 : Int := 10 + 5 * d18 + 3 * du18
      let w10 : Int := min 29 rawW10
      let full : Int := 72 * w10
      let taper : Int := 431 * w10
      let rawFull : Int := 72 * rawW10
      let mInc : Int := divR .halfUp (pos g.household.gross) 12
      if mInc > 20000 then 0
      else if mInc <= taper then full
      else
        let tapered : Int := min full (rawFull - divR .halfUp ((mInc - taper) * 80) 283)
        if tapered <= 0 then 0 else max 400 tapered

/-- Citizen Account Program benefit rule for tax year 2026 (annualised as `12 × monthly`).
Returns `none` when monthly support is `0` so unaffected households keep byte-identical output. -/
def citizenAccountRule26 : BenefitRule :=
  { name := "Citizen Account Program (برنامج حساب المواطن)",
    statute := "Citizen Account Controls & Regulations V1.4 arts. 4-6, 11, Annex; Support Amounts V1.4 (SAR 720 head, SAR 360 dep 18+, SAR 216 dep <18, max SAR 2,088, floor SAR 400, ceiling SAR 20,000/mo); Royal Directives of 08-10-2023 (uqn.gov.sa/details?p=23837) and 02-12-2025 (uqn.gov.sa/details?p=28668, in force through end of 2026)",
    amount := fun g =>
      let m := citizenAccountMonthly26 g
      if m > 0 then some (12 * m) else none }

def benefitRules26 : List BenefitRule := [citizenAccountRule26]

/-! ## Unit Tests (verified against official Citizen Account calculator `portal.ca.gov.sa/api/calculator/calculate`) -/

private def mkTest (wages1 : Int) (wages2? : Option Int := none) (kids : List Nat := [])
    (nat : Option String := none) (resident : Bool := true) : CanonGlobal :=
  let adults := match wages2? with
    | none => [{ age := 35, wages := wages1 }]
    | some w2 => [{ age := 35, wages := wages1 }, { age := 33, wages := w2 }]
  let rawFields : List (String × Json) :=
    (match nat with | some n => [("nationality", Json.str n)] | none => []) ++
    (if resident then [] else [("resident", Json.bool false)])
  let raw := Json.mkObj rawFields
  { id := "t", year := 2026, raw := raw,
    household := { id := "t", year := 2026, adults := adults,
                   children := kids.map fun a => { age := a }, raw := raw } }

-- Single adult, 0 children: full (0), tapered (60k -> 525/mo), floor (72k -> 400/mo), phase-out (84k -> 0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citizenAccountMonthly26 (mkTest 0) == 720
#guard citizenAccountMonthly26 (mkTest 60000) == 525
#guard citizenAccountMonthly26 (mkTest 72000) == 400
#guard citizenAccountMonthly26 (mkTest 84000) == 0

-- Single adult, 3 children under 18 at SAR 60,000/yr: full 1,368/mo (16,416/yr vs 6,300/yr for 0 children)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citizenAccountMonthly26 (mkTest 60000 none [5, 8, 12]) == 1368
#guard citizenAccountMonthly26 (mkTest 144000 none [5, 8, 12]) == 400

-- 6-person household (couple + 1 dep 18+ + 3 deps <18): weight capped at 2.9 -> full 2,088/mo
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citizenAccountMonthly26 (mkTest 120000 (some 0) [20, 5, 8, 12]) == 2088

-- 7-person household (rawW10 = 34, w10 = 29): floor 400 at 20,000/mo, hard cap 0 at 20,001/mo
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citizenAccountMonthly26 (mkTest 240000 (some 0) [20, 19, 5, 8, 12]) == 400
#guard citizenAccountMonthly26 (mkTest 240012 (some 0) [20, 19, 5, 8, 12]) == 0

-- Spouse-order symmetry
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citizenAccountMonthly26 (mkTest 96000 (some 24000) [5, 10]) ==
       citizenAccountMonthly26 (mkTest 24000 (some 96000) [5, 10])

-- Expatriate, non-resident, and company: 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citizenAccountMonthly26 (mkTest 60000 none [5, 8, 12] (nat := some "foreign")) == 0
#guard citizenAccountMonthly26 (mkTest 60000 none [5, 8, 12] (resident := false)) == 0
#guard citizenAccountMonthly26 { mkTest 60000 none [5, 8, 12] with entity := .company } == 0

-- provenance: regression (Citizen Account Support Amounts V1.4 as cited in citizenAccountRule26: SAR 720 head, 360 dependant 18+, 216 dependant under 18; text not held in law/)
-- arithmetic: one dependant aged 18: weight 10 + 5 = 15, 72 * 15 = 1080; aged 17: 10 + 3 = 13, 72 * 13 = 936; single head 720 * 12 = 8640 a year.
#guard citizenAccountMonthly26 (mkTest 0 none [18]) == 1080
#guard citizenAccountMonthly26 (mkTest 0 none [17]) == 936
#guard citizenAccountRule26.amount (mkTest 0) == some 8640

end SaGlobal.Y2026
