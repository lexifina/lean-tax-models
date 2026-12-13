import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Philippines 2026: Pantawid Pamilyang Pilipino Program (4Ps) conditional cash grants

## Legal authorities (verified official sources)
1. **Republic Act No. 11310** ("Pantawid Pamilyang Pilipino Program (4Ps) Act", approved 2019-04-17,
   effective 2019-07-09; held official text `philippines-law.git` `ra/2019/11310/sec-003.md`..`sec-017.md`
   and `https://lawphil.net/statutes/repacts/ra2019/ra_11310_2019.html`):
   - **Sec. 3(i)**: "Poor refers to households whose income falls below the poverty threshold as defined by the
     National Economic and Development Authority (NEDA) and cannot afford in a sustained manner to provide their
     minimum basic needs of food, health, education, housing, or other essential amenities of life."
   - **Sec. 6**: Eligible households are those that:
     "(a) Classified as poor and near-poor based on the Standardized Targeting System and the poverty threshold
     issued by the Philippine Statistics Authority (PSA) at the time of selection;
     (b) Have members who are aged zero (0) to eighteen (18) years old or have members who are pregnant at the
     time of registration; and
     (c) Willing to comply with the conditions specified by this Act."
   - **Sec. 7**: Conditional cash transfer grant rates (in force 2019–2026; unamended by any 2020–2026 RA):
     - **(a)** Day care and elementary: "not lower than Three hundred pesos (P300.00) per month for a maximum
       of ten (10) months a year" (PHP 3,000/year).
     - **(b)** Junior high school: "not lower than Five hundred pesos (P500.00) per month for a maximum of
       ten (10) months a year" (PHP 5,000/year).
     - **(c)** Senior high school: "not lower than Seven hundred pesos (P700.00) per month for a maximum of
       ten (10) months a year" (PHP 7,000/year).
     - **(d)** Health and nutrition: "not lower than Seven hundred fifty pesos (P750.00) per month for a maximum
       of twelve (12) months a year" (PHP 9,000/year).
   - **Sec. 11**: (b) children 0–5 preventive health check-ups; (d) children 3–4 day care/pre-school >= 85%
     attendance; (e) children 5–18 elementary or secondary school >= 85% attendance.
2. **Implementing Rules and Regulations (IRR) of RA No. 11310** (DSWD, 2019;
   `https://pantawid.dswd.gov.ph/wp-content/uploads/2020/02/RA-11310.pdf`,
   SHA-256 `7db752d195d17c88902fb3daccf884581f152cabc37253af39093a4e8a57d4a8`):
   - **Rule IV Sec. 5(t)**: Only households whose members are resident Filipino citizens are qualified.
   - **Rule VI Sec. 10–11**: PHP 300/500/700 x 10 months; PHP 750/month x 12 months fixed per household.
   - **Rule XV Sec. 34(a)**: Exit when last monitored child turns 19.
3. **DSWD Memorandum Circular No. 20, Series of 2023** (2023-11-13;
   `https://pantawid.dswd.gov.ph/wp-content/uploads/2026/09/MC_2023-020.pdf`,
   SHA-256 `08abd5bf7d05fa001d222f23a28b3ae724f7c5c1f7601b5443c31b40cd4d6a6d`) and
   **DSWD 4Ps Official FAQ** (`https://pantawid.dswd.gov.ph/faq/`, updated 2026-10-07):
   - **Sec. VIII(b)**: PHP 300/month ECCD/Kindergarten/Elementary, PHP 500/month JHS, PHP 700/month SHS,
     for a maximum of three (3) eligible children per household and a maximum of 10 months per year.
   - **Sec. VIII(c)**: PHP 750/month health grant fixed per household independent of member count.
4. **Republic Act No. 10533** (Enhanced Basic Education Act of 2013, Sec. 4; held `philippines-law.git`
   `ra/2013/10533/sec-004.md`): school age mapping — ages 3–4 day care/ECCD, 5 kindergarten, 6–11 elementary
   (PHP 300/mo); ages 12–15 junior high school (PHP 500/mo); ages 16–18 senior high school (PHP 700/mo).
5. **PSA Official Poverty Threshold** (2023 Full Year Official Poverty Statistics — latest published PSA
   official threshold in force as of 2026; revised thresholds expected end-2026):
   - Cited in **PIDS Discussion Paper No. 2026-01** (Jan 2026,
     `https://pidswebs.pids.gov.ph/CDN/document/pidsdps2601.pdf`,
     SHA-256 `ffcf7726942259961caa8a6e35a5bd5a6817c510b3eb89dac4276999421de05d`, Table 9):
     "Poor | Less than poverty line | Less than 13,873" (PHP/month for a family of 5).
   - Cited in **PIDS Policy Note No. 2026-17** (2026,
     `https://pidswebs.pids.gov.ph/CDN/document/pidspn2617.pdf`,
     SHA-256 `a455421b49ea9438725de38a3a991b3c608b3395690692b8bd11ab2c02bba2ac`):
     "official monthly threshold of PHP 13,873" (family of 5; PHP 166,476/year for family of 5 =
     PHP 33,295.20/year per capita). Carried forward from 2023 PSA release pending end-2026 PSA update.
6. **PIT unchanged**: Personal/additional dependent exemptions under NIRC Sec. 35 were repealed effective
   2018-01-01 by RA No. 10963 (TRAIN Law), Sec. 12; PIT computation is untouched.

## Provision conditions and modelling status
- Tax year 2026 scope (`m.year == "2026"`): **modelled** (2025 base model is left byte-for-byte unchanged).
- Household entity (non-company): **modelled** (`g.entity == .household && !g.companyOnly`).
- Resident Filipino citizen household (IRR Rule IV Sec. 5(t)): **input flag** (`resident`, `taxResident`,
  `nationality` on adults in JSON; defaults to resident Filipino when unstated).
- Child aged 0–18 present in household (RA 11310 Sec. 6(b), IRR Rule XV Sec. 34(a)): **modelled**.
- Pregnant adult member without children aged 0–18 (RA 11310 Sec. 6(b)): **not modelled** (no pregnancy input field).
- Income strictly below PSA poverty threshold scaled by household size (RA 11310 Sec. 3(i), Sec. 6(a)): **modelled**
  using PSA 2023 official threshold (PHP 166,476/year per family of 5, i.e., `annualInc * 5 < 166476 * hhSize`).
- Standardized Targeting System (Listahanan proxy means test) and regional/provincial poverty threshold variation:
  **not modelled**.
- Compliance with Sec. 11 health check-ups, >= 85% school attendance, Family Development Sessions, and 7-year
  maximum duration (as extended under EO No. 120 / MC 21 s. 2026): **not modelled** (assumed met for eligible
  poor households).
- Administrative non-statutory grants (rice subsidy PHP 600/month under GAA; First 1,000 Days grant under
  DSWD MC 02 s. 2025 / MC 10 s. 2026): **not modelled** (not codified in RA 11310 Sec. 7).
-/

namespace PhGlobal.Y2026.FourPs
open TaxKernel TaxKernel.Global Lean

/-- PSA 2023 Full Year Official Poverty Threshold for a family of 5 (PHP 13,873/month x 12 = PHP 166,476/year;
latest official PSA threshold in force in 2026 pending end-2026 PSA update). -/
def povertyThresholdFamily5 : Int := 166476

/-- Annual health and nutrition grant per eligible household: PHP 750/month x 12 months (RA 11310 Sec. 7(d)). -/
def healthGrantAnnual : Int := 9000

/-- Maximum number of monitored children receiving education grants per household (DSWD MC 20 s. 2023 Sec. VIII(b)). -/
def maxEduChildren : Nat := 3

/-- Annual education grant (10 school months) by child age (RA 11310 Sec. 7(a)-(c); RA 10533 Sec. 4):
- Ages 16–18 (senior high school): PHP 700/mo x 10 = PHP 7,000/yr
- Ages 12–15 (junior high school): PHP 500/mo x 10 = PHP 5,000/yr
- Ages 3–11 (day care/ECCD, kindergarten, elementary): PHP 300/mo x 10 = PHP 3,000/yr
- Ages 0–2: PHP 0 (under day care age; household remains eligible for health grant). -/
def eduGrantForAge (age : Nat) : Int :=
  if 16 <= age && age <= 18 then 7000
  else if 12 <= age && age <= 15 then 5000
  else if 3 <= age && age <= 11 then 3000
  else 0

private def insertDesc (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x >= y then x :: y :: ys else y :: insertDesc x ys

private def sortDesc (xs : List Int) : List Int :=
  xs.foldl (fun acc x => insertDesc x acc) []

/-- IRR Rule IV Sec. 5(t): only households whose members are resident Filipino citizens are qualified.
Defaults to true when `resident`, `taxResident`, and `nationality` are unstated. -/
def residentFilipino (g : CanonGlobal) : Bool :=
  let rawAdults := (TaxKernel.K.«adults».arr g.household.raw).toList
  rawAdults.all fun a =>
    TaxKernel.K.«resident».bool a true &&
    TaxKernel.K.«taxResident».bool a true &&
    (let nat := (TaxKernel.K.«nationality».str a).toUpper
     nat == "" || nat == "PH" || nat == "PHL")

/-- Annual household income for the poverty threshold test: household gross income plus positive structured
`incomes` records. -/
def annualIncome (g : CanonGlobal) : Int :=
  g.household.gross + isum (g.incomes.map fun i => pos i.amount)

/-- Compute the annual statutory 4Ps conditional cash transfer (RA 11310 Sec. 7), or `none` if ineligible. -/
def fourPsAmount (g : CanonGlobal) : Option Int :=
  if g.entity != .household || g.companyOnly then none
  else if !residentFilipino g then none
  else
    let eligibleChildren := g.household.children.filter fun c => c.age <= 18
    if eligibleChildren.isEmpty then none
    else
      let hhSize : Int := Int.ofNat (max 1 (g.household.adults.length + g.household.children.length))
      let inc : Int := annualIncome g
      if inc * 5 >= povertyThresholdFamily5 * hhSize then none
      else
        let eduGrants := sortDesc (eligibleChildren.map fun c => eduGrantForAge c.age)
        let eduTotal := isum (eduGrants.take maxEduChildren)
        some (healthGrantAnnual + eduTotal)

def rule : BenefitRule :=
  { name := "4Ps conditional cash transfer (Pantawid Pamilyang Pilipino Program)"
    statute := "RA No. 11310 (4Ps Act), ss. 3(i), 6, 7; IRR Rule IV s. 5(t), Rule VI ss. 10-11; DSWD MC 20 s. 2023 s. VIII(b)-(c); PSA 2023 official poverty threshold (PHP 13,873/mo family of 5)"
    amount := fourPsAmount }

/-- Apply 4Ps only to the 2026 model, leaving the 2025 base model byte-for-byte untouched. -/
def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (toString m.year) == "2026" then m.withBenefits [rule] else m }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem dated_base (d : DatedModel) : (dated d).base = d.base := rfl

/-! ## Unit checks -/
private def mkHH (wages : Int) (ages : List Nat) (raw : Json := Json.null) : CanonGlobal :=
  { id := "t"
    year := 2026
    entity := .household
    household :=
      { id := "t"
        year := 2026
        adults := [{ wages }]
        children := ages.map fun a => { age := a }
        raw } }

-- 0 children at low income -> none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fourPsAmount (mkHH 30000 []) == none
-- 3 children (ages 4, 8, 13) at PHP 30,000 -> 9,000 health + 5,000 JHS + 3,000 + 3,000 elem = 20,000
#guard fourPsAmount (mkHH 30000 [4, 8, 13]) == some 20000
-- 3 children above poverty threshold (PHP 300,000) -> none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fourPsAmount (mkHH 300000 [4, 8, 13]) == none
-- 4 children (ages 4, 8, 13, 17) -> capped at top 3 education grants (7000+5000+3000) + 9000 = 24000
#guard fourPsAmount (mkHH 30000 [4, 8, 13, 17]) == some 24000
-- 1 infant (age 1) -> health grant only (9,000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fourPsAmount (mkHH 30000 [1]) == some 9000
-- Child aged 19 -> ineligible
#guard fourPsAmount (mkHH 30000 [19]) == none
-- Exact threshold boundary for family of 5 (2 adults + 3 children): 166,475 eligible, 166,476 ineligible
private def mkFam5 (wages : Int) : CanonGlobal :=
  { id := "f5", year := 2026, entity := .household,
    household := { id := "f5", year := 2026, adults := [{ wages }, {}],
                   children := [{ age := 6 }, { age := 8 }, { age := 10 }] } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fourPsAmount (mkFam5 166475) == some 18000
#guard fourPsAmount (mkFam5 166476) == none
-- Non-resident adult -> ineligible
private def nonResJson : Json :=
  Json.mkObj [("adults", Json.arr #[Json.mkObj [("wages", Lean.toJson (30000 : Int)), ("resident", Lean.toJson false)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fourPsAmount (mkHH 30000 [6] nonResJson) == none

end PhGlobal.Y2026.FourPs
