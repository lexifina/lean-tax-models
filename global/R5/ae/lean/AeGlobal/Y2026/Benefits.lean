import TaxKernel.Global2
import TaxKernel.Global2.Benefits
import AeTax.Basic

/-!
# United Arab Emirates: tax year 2026 federal household social benefits

Tax year in force: 2026 (federal nationwide programme; emirate top-ups are not modelled).

## Official sources verified (HTTP 200)
1. **Cabinet Resolution No. 58 of 2025 Regarding Inflation Allowance (Food allowance)**:
   - UAE Government Portal (`u.ae`, updated 03 Nov 2026):
     EN `https://u.ae/en/information-and-services/social-affairs/social-welfare/social-welfare-programmes`
     (SHA-256 `97f7ba5a60cabdc7d763647bb10a96d92169d830bfd6faecb812edb42cee0600`)
     AR `https://u.ae/ar/information-and-services/social-affairs/social-welfare/social-welfare-programmes`
     Quote (AR): «علاوة المواد الغذائية: تعادل علاوة المواد الغذائية 75% من قيمة التضخم في أسعار المواد الغذائية،
     وتُطبَّق وفق القيم التالية: الزوج: 500 درهم، الزوجة: 500 درهم، الأبناء: 250 لكل ابن، إلى 4 أبناء»
     «شروط استحقاق علاوة التضخم: أن يكون المستفيد الأساسي (أو زوجته) عاملاً ومؤمناً عليه لدى أحد صناديق التأمينات
     والمعاشات في الدولة أو محالاً إلى التقاعد. أن يبلغ المستفيد الأساسي سن (21) عاماً. أن يقل إجمالي الدخل الشهري
     للأسرة عن (25,000) ألف درهم. أن يقل سن المستفيد الابن عن (21) عاماً.»
   - Ministry of Community Empowerment (MoCE) Inflation Allowance Service Card (updated 03/12/2026):
     AR `https://www.moce.gov.ae/ar/w/applying-for-inflation-allowance`
     (SHA-256 `89e073589fe783cbb007e18eaeedef01764262bf26e07265d10b08a24caf35c4`)
     EN `https://www.moce.gov.ae/en/w/applying-for-inflation-allowance`
     Quote (AR): «الأرمل/الأرملة أو المطلق/المطلقة الحاضنين لإبن واحد على الأقل دون 21 عاماً»
   - MoCE Services Guide PDF (11 Dec 2025):
     `https://www.moce.gov.ae/documents/d/guest/ministry-of-community-empowerment-services-guide-dec-11-2025-pdf-1`
     (SHA-256 `c8fc4168f76c9db1ef7fe6109a72e34c485d93bf738edb460cb74e27054a1068`)

   Conditions & modelling status:
   - UAE national (`AeTax.nationality c == "national"`): **modelled** (input flag `nationality`, defaults to `"national"`).
   - Total household monthly income `< AED 25,000` (`< AED 300,000/yr`): **modelled**.
   - Married family: primary beneficiary age `>= 21` and beneficiary or spouse employed & pension-insured
     (`age >= 18 && wages > 0`) or retired (`pension > 0`) or senior (`age >= 60`): **modelled**.
   - Single custodian with `>= 1` child under 21 (`!isMarried && adults.length == 1 && eligibleChildren > 0 && age >= 21`, employed/insured, retired, or senior):
     **modelled** (widowed/divorced marital subcategory not distinguished in `HouseholdLine`).
   - Senior citizen (`age >= 60`): **modelled**.
   - Child age `< 21`, capped at 4 children: **modelled**.
   - Widows / divorced women aged 45+ without children: **not modelled** (`sex` and widowed/divorced status not in `HouseholdLine`).
   - 75% monthly CPI food-inflation adjustment below the statutory cap: **not modelled** (no monthly food CPI input;
     statutory maximum caps of AED 500 / 500 / 250 per child up to 4 children are applied).
   - Fuel allowance and electricity & water allowance (Cabinet Resolution No. 58 of 2025): **not modelled**
     (no fuel price or utility consumption inputs).

2. **Federal Decree-Law No. 23 of 2024 on Social Support and Empowerment (Arts. 6–8) — Basic Social Support Allowance**:
   - UAE Government Portal (`u.ae`, above), MoCE Services Guide PDF p. 24 (above), and MoCE Official Allowance
     Calculator (`https://www.moce.gov.ae/o/allowance-calc/assets/index-5909decf.js`,
     SHA-256 `0dfc2dae3407a18901e7af67b6f2e38da2239cece6bde7264db7296121d17a07`).
   - Quote (AR, `u.ae`): «علاوة الأبناء (تصرف للأبناء حتى سن 21 عاماً، أو 25 عاماً في حال استمرارهم في التعليم العالي.
     تتوقف عند التخرج أو الزواج أو الالتحاق بالعمل، أيها يأتي أولاً)»
   - Monthly threshold (`خط الاستحقاق`):
     - Primary beneficiary by age: 21–29: AED 5,000; 30–39: AED 7,000; 40–49: AED 9,000; 50–59: AED 11,000; 60+: AED 13,000.
     - Spouse: +AED 3,500.
     - Children (`age < 21`): 1: AED 2,400; 2: AED 4,000; 3: AED 5,600; n >= 4: `5,600 + 800 * (n - 3)`.
   - Annual top-up: `pos (12 * monthlyThreshold - annualHouseholdIncome)`.

   Conditions & modelling status:
   - UAE national (`AeTax.nationality c == "national"`): **modelled**.
   - Permanent UAE residence: **not modelled** (no residence field in `HouseholdLine`; applies to resident household inputs).
   - Primary beneficiary age `>= 21`: **modelled** (using `max` of adult ages for spouse-swap invariance).
   - Able-bodied work / retirement condition (if age `< 55`, employed & pension-insured or retired): **modelled**.
   - Eligible family categories (married family, single parent with child `< 21`, or senior `age >= 60`; able-bodied
     unmarried adults `< 60` with no children excluded per MoCE Services Guide p. 24): **modelled**.
   - Child higher-education extension (ages 21–24), child marriage/employment cessation, inability-to-work medical
     exemption, and asset-ceiling check: **not modelled** (fields absent from `HouseholdLine`).
-/

namespace AeGlobal.Y2026

open TaxKernel TaxKernel.Global

def isNational (c : HouseholdLine) : Bool :=
  AeTax.nationality c == "national"

def isMarried (c : HouseholdLine) : Bool :=
  c.married || c.str? "marital" == some "married"

def hasSpouse (c : HouseholdLine) : Bool :=
  isMarried c && c.adults.length == 2

/-- Highest adult age in the household; invariant under spouse order swaps. -/
def primaryAge (c : HouseholdLine) : Nat :=
  c.adults.foldl (fun m a => max m a.age) 0

/-- Mandatory UAE pension-fund insured worker (FDL 57/2023 / FL 7/1999: national age >= 18 with wages > 0). -/
def isEmployedInsured (a : Adult) : Bool :=
  a.age >= 18 && a.wages > 0

def isRetired (a : Adult) : Bool :=
  a.pension > 0

def anyEmployedOrRetired (c : HouseholdLine) : Bool :=
  c.adults.any (fun a => isEmployedInsured a || isRetired a)

def anySenior (c : HouseholdLine) : Bool :=
  c.adults.any (fun a => a.age >= 60)

def eligibleChildren (c : HouseholdLine) : Nat :=
  c.childrenUnder 21

def annualHouseholdIncome (g : CanonGlobal) : Int :=
  pos (g.household.gross + isum (g.incomes.map (·.amount)))

/-- Monthly food inflation allowance cap in AED under Cabinet Resolution No. 58 of 2025 (tax year 2026). -/
def inflationFoodMonthly (g : CanonGlobal) : Int :=
  let c := g.household
  if !isNational c || c.adults.isEmpty || annualHouseholdIncome g >= 300000 then 0
  else
    let pAge := primaryAge c
    let nCh := eligibleChildren c
    let chCap := min 4 nCh
    if isMarried c then
      if pAge >= 21 && (anyEmployedOrRetired c || anySenior c) then
        (if hasSpouse c then 1000 else 500) + 250 * Int.ofNat chCap
      else 0
    else if c.adults.length == 1 && nCh > 0 then
      if pAge >= 21 && (anyEmployedOrRetired c || anySenior c) then 500 + 250 * Int.ofNat chCap else 0
    else if c.adults.length == 1 && nCh == 0 && pAge >= 60 then
      500
    else 0

def inflationFoodRule26 : BenefitRule :=
  { name := "Inflation allowance (food)"
    statute := "Cabinet Resolution No. 58 of 2025 (food allowance): AED 500/mo husband, AED 500/mo wife, AED 250/mo per child under 21 (up to 4 children) for qualifying Emirati households with total monthly income below AED 25,000 (maximum statutory cap; 2026)"
    amount := fun g =>
      let ann := 12 * inflationFoodMonthly g
      if ann > 0 then some ann else none }

/-- Monthly Basic Social Support Allowance head threshold (AED/mo) under FDL 23/2024 Arts. 6-8 (MoCE 2026 schedule). -/
def basicHeadMonthly (age : Nat) : Int :=
  if age < 21 then 0
  else if age < 30 then 5000
  else if age < 40 then 7000
  else if age < 50 then 9000
  else if age < 60 then 11000
  else 13000

/-- Monthly Basic Social Support Allowance children's threshold (AED/mo) under FDL 23/2024 Art. 8 (MoCE 2026 schedule). -/
def basicChildrenMonthly (n : Nat) : Int :=
  match n with
  | 0 => 0
  | 1 => 2400
  | 2 => 4000
  | 3 => 5600
  | k => 5600 + 800 * Int.ofNat (k - 3)

/-- Annual Basic Social Support Allowance top-up (AED/yr) under FDL 23/2024 Arts. 6-8 (tax year 2026). -/
def basicAllowanceAnnual (g : CanonGlobal) : Int :=
  let c := g.household
  let pAge := primaryAge c
  if !isNational c || c.adults.isEmpty || pAge < 21 then 0
  else
    let nCh := eligibleChildren c
    let qualifies :=
      if isMarried c then anyEmployedOrRetired c || pAge >= 55
      else if c.adults.length == 1 && nCh > 0 then anyEmployedOrRetired c || pAge >= 55
      else if c.adults.length == 1 && nCh == 0 && pAge >= 60 then true
      else false
    if !qualifies then 0
    else
      let monthlyThreshold :=
        basicHeadMonthly pAge + (if hasSpouse c then 3500 else 0) + basicChildrenMonthly nCh
      pos (12 * monthlyThreshold - annualHouseholdIncome g)

def basicAllowanceRule26 : BenefitRule :=
  { name := "Basic social support allowance"
    statute := "Federal Decree-Law No. 23 of 2024 arts. 6-8 (MoCE 2026 schedule): top-up to monthly household threshold (head AED 5,000-13,000 by age, spouse AED 3,500, children under 21 AED 2,400/4,000/5,600/+800) for qualifying Emirati households"
    amount := fun g =>
      let ann := basicAllowanceAnnual g
      if ann > 0 then some ann else none }

def benefitRules26 : List BenefitRule :=
  [basicAllowanceRule26, inflationFoodRule26]

/-! ## Unit checks -/

private def mkHH (id : String) (married : Bool) (adults : List Adult) (children : List Child)
    (nat : Option String := none) : CanonGlobal :=
  let raw := match nat with
    | some n => Lean.Json.mkObj [("id", Lean.Json.str id), ("nationality", Lean.Json.str n)]
    | none => Lean.Json.mkObj [("id", Lean.Json.str id)]
  CanonGlobal.ofCanon { id, year := 2026, married, adults, children, raw }

private def totalBen (g : CanonGlobal) : Int :=
  (inflationFoodRule26.amount g).getD 0 + (basicAllowanceRule26.amount g).getD 0

-- Married national (age 35/33), wages 180,000 (< 300,000): basic = 0 (174,000 < 180,000), food = (1000 + 250*n)*12
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalBen (mkHH "m0" true [{ age := 35, wages := 180000 }, { age := 33 }] []) == 12000
#guard totalBen (mkHH "m1" true [{ age := 35, wages := 180000 }, { age := 33 }] [{ age := 5 }]) == 15000
#guard totalBen (mkHH "m2" true [{ age := 35, wages := 180000 }, { age := 33 }] [{ age := 5 }, { age := 8 }]) == 18000
-- 4 children: food = (1000 + 4*250)*12 = 24,000; basic threshold = (7000+3500+6400)*12 = 202,800 -> basic = 22,800
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inflationFoodRule26.amount (mkHH "m4" true [{ age := 35, wages := 180000 }, { age := 33 }] [{ age := 2 }, { age := 5 }, { age := 8 }, { age := 12 }])).getD 0 == 24000
#guard (basicAllowanceRule26.amount (mkHH "m4" true [{ age := 35, wages := 180000 }, { age := 33 }] [{ age := 2 }, { age := 5 }, { age := 8 }, { age := 12 }])).getD 0 == 22800
#guard totalBen (mkHH "m4" true [{ age := 35, wages := 180000 }, { age := 33 }] [{ age := 2 }, { age := 5 }, { age := 8 }, { age := 12 }]) == 46800
-- 5th child: food capped at 4 children (24,000), basic threshold rises to (7000+3500+7200)*12 = 212,400 -> basic = 32,400
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inflationFoodRule26.amount (mkHH "m5" true [{ age := 35, wages := 180000 }, { age := 33 }]
  [{ age := 2 }, { age := 5 }, { age := 8 }, { age := 12 }, { age := 15 }])).getD 0 == 24000
#guard (basicAllowanceRule26.amount (mkHH "m5" true [{ age := 35, wages := 180000 }, { age := 33 }]
  [{ age := 2 }, { age := 5 }, { age := 8 }, { age := 12 }, { age := 15 }])).getD 0 == 32400

-- Lower wages 120,000: basic allowance kicks in (0 ch: 126,000-120,000=6,000; 2 ch: 174,000-120,000=54,000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (basicAllowanceRule26.amount (mkHH "l0" true [{ age := 35, wages := 120000 }, { age := 33 }] [])).getD 0 == 6000
#guard (basicAllowanceRule26.amount (mkHH "l2" true [{ age := 35, wages := 120000 }, { age := 33 }] [{ age := 5 }, { age := 8 }])).getD 0 == 54000
#guard totalBen (mkHH "l2" true [{ age := 35, wages := 120000 }, { age := 33 }] [{ age := 5 }, { age := 8 }]) == 72000

-- Boundary at AED 25,000/mo = AED 300,000/yr
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalBen (mkHH "b1" true [{ age := 35, wages := 299999 }, { age := 33 }] [{ age := 5 }]) == 15000
#guard totalBen (mkHH "b2" true [{ age := 35, wages := 300000 }, { age := 33 }] [{ age := 5 }]) == 0

-- Spouse-swap symmetry
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalBen (mkHH "sw1" true [{ age := 35, wages := 120000 }, { age := 33, wages := 0 }] [{ age := 5 }]) ==
       totalBen (mkHH "sw2" true [{ age := 33, wages := 0 }, { age := 35, wages := 120000 }] [{ age := 5 }])

-- Single adult < 60 with 0 children: ineligible; single parent with 1 child: eligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalBen (mkHH "s0" false [{ age := 35, wages := 180000 }] []) == 0
#guard totalBen (mkHH "s1" false [{ age := 35, wages := 180000 }] [{ age := 5 }]) == 9000
#guard totalBen (mkHH "s1_low" false [{ age := 35, wages := 90000 }] [{ age := 5 }]) == 22800 + 9000

-- Senior single adult aged 65 with pension 120,000: basic = 156,000 - 120,000 = 36,000; food = 6,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalBen (mkHH "sen" false [{ age := 65, pension := 120000 }] []) == 42000

-- Expatriate and GCC nationals: ineligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalBen (mkHH "exp" true [{ age := 35, wages := 180000 }, { age := 33 }] [{ age := 5 }] (some "expatriate")) == 0
#guard totalBen (mkHH "gcc" true [{ age := 35, wages := 180000 }, { age := 33 }] [{ age := 5 }] (some "gcc")) == 0

-- Child age cutoff (< 21) and primary beneficiary age cutoff (>= 21)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalBen (mkHH "c20" true [{ age := 35, wages := 180000 }, { age := 33 }] [{ age := 20 }]) == 15000
#guard totalBen (mkHH "c21" true [{ age := 35, wages := 180000 }, { age := 33 }] [{ age := 21 }]) == 12000
#guard totalBen (mkHH "a20" true [{ age := 20, wages := 180000 }, { age := 20 }] [{ age := 1 }]) == 0

-- provenance: statute (Cabinet Resolution No. 58 of 2025 art. 6 (law/ae_cr58_2025_inflation_mirror2026.md): «(500) خمسمائة درهم للمستفيد الأساسي», «(500) خمسمائة درهم لزوجة واحدة مواطنة», «(250) مائتان وخمسون درهماً، لكل ابن» «وبحد أقصى (4) أربعة أبناء», household monthly income below «(25,000)» = AED 300,000 a year. Married national 35/33, wages 297,353, children 3, 9, 16: monthly 500 + 500 + 3 * 250 = 1,750, annual 1,750 * 12 = 21,000; wages 300,000 (not below 25,000 * 12): 0)
#guard (inflationFoodRule26.amount (mkHH "s3" true [{ age := 35, wages := 297353 }, { age := 33 }] [{ age := 3 }, { age := 9 }, { age := 16 }])).getD 0 == 21000
#guard (inflationFoodRule26.amount (mkHH "s4" true [{ age := 35, wages := 300000 }, { age := 33 }] [{ age := 3 }, { age := 9 }, { age := 16 }])).getD 0 == 0

end AeGlobal.Y2026
