import RsGlobal.Y2026.Pit.Params
import RsGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Serbia 2026: 70 % PIT & SSC base reduction for newly settled taxpayers (ZPDG arts. 12a(2), 15v; ZDOSO art. 15a)

Official held sources (Ministry of Finance of the Republic of Serbia, editorial consolidations through Sl. glasnik RS 80/2026;
2026 dinar thresholds adjusted by Sl. glasnik RS 115/2025, effective 2026-01-01):
* Закон о порезу на доходак грађана (ЗПДГ): `exchange/law/RS/RS_MFIN_PIT_80_26.docx`
  (URL `https://www.mfin.gov.rs//upload/media/MOq4eO_6aa14ac8c7a47.docx`, fetched 2026-11-27,
  SHA-256 `a2d30e02d6bcb05e409da77786768afe224794840b06bff8bcdc6786f8ab522c`).
  - чл. 12а ст. 2 (Сл. гласник РС 86/2019): «Динарски износи месечних зарада из члана 15в ст. 5. и 6. овог закона
    представљају износ две, односно три просечне месечне зараде у Републици исплаћене, односно остварене у периоду за
    претходних 12 месеци почев од месеца септембра у текућој години, за који период су објављени подаци републичког
    органа надлежног за послове статистике.»
    Note on statutory text ordering: art. 12a(2) pairs paras. 5 and 6 with "две, односно три" (2× then 3×), whereas
    the published amounts in Sl. glasnik RS 115/2025 set art. 15v(5) to 3× (`439.692` RSD) and art. 15v(6) to 2×
    (`293.128` RSD) of the 12-month average monthly gross salary (`146.564` RSD).
  - чл. 15в ст. 1: «Основицу пореза на зараде за новонастањеног обвезника ... чини основица из члана 15а став 2.
    овог закона умањена за 70%.»
  - чл. 15в ст. 2–3: qualified RS-resident employer (unrelated to prior employer, or returnee was RS tax resident ≥ 3
    years since 1990).
  - чл. 15в ст. 4: (1) not predominantly in RS in the 24 months prior to contract signing; or (2) under age 40 at
    contract signing («у моменту закључења уговора о раду ... има мање од 40 година живота») and predominantly abroad
    in the 12 months prior for further education/training.
  - чл. 15в ст. 5 (Сл. гласник РС 115/2025, 2026): Category 1 monthly wage «већа од 439.692 динара».
  - чл. 15в ст. 6 (Сл. гласник РС 115/2025, 2026): Category 2 monthly wage «већа од 293.128 динара».
  - чл. 15в ст. 7: settles in RS concurrently or within a reasonable time; RS tax resident by centre of vital
    interests and under applicable double-tax treaties.
  - чл. 15в ст. 8: 5-year period from contract signing while conditions of paras. 5, 6 and 7 continue to be met.
* Закон о доприносима за обавезно социјално осигурање (ЗДОСО): `exchange/law/RS/RS_MFIN_SSC_80_26.docx`
  (URL `https://www.mfin.gov.rs//upload/media/c59gCf_6aa14bd2e2c04.docx`, fetched 2026-11-27,
  SHA-256 `94cf81b877872e566af4c4233b2a28cbf8ae5bf046b9cd4c2e9728810bd50af8`).
  - чл. 15а ст. 1: «Основица доприноса за запослене и за послодавце, за новонастањеног обвезника по основу чије зараде
    се остварује право на умањење основице пореза на зараде сагласно закону којим се уређује порез на доходак грађана,
    је зарада умањена за 70%.» (subject to 2026 monthly min/max bases `51.297`–`732.820` RSD under arts. 36, 41;
    Сл. гласник РС 112/2025).
  - чл. 15а ст. 2: additionally requires RS compulsory social security insured status and social security treaty insured
    status (governs EE and ER SSC reduction independently of PIT relief).

## Input keys (adult JSON object; `rs_literalArt12a2` also falls back to household JSON)
* `rs_newlySettled` (Bool, default `false`): taxpayer claims newly settled status (arts. 15v(1), 15v(4), 15v(9)).
* `rs_newlySettledCategory` (Int, `1` | `2`, default `1`): art. 15v(4)(1) vs art. 15v(4)(2).
* `rs_literalArt12a2` (Bool, default `false`): when `false`, uses published Sl. glasnik RS 115/2025 thresholds
  (`439,692` for Cat 1, `293,128` for Cat 2); when `true`, applies the literal art. 12a(2) ordering
  (`293,128` for Cat 1, `439,692` for Cat 2).
* `rs_ageAtContract` (Int, optional): age at contract signing for Cat 2 `< 40` test (art. 15v(4)(2)); if omitted,
  uses explicit JSON `"age"` `< 40` when `"age"` is present.
* `rs_yearsSinceContract` (Int, optional): years since contract signing (art. 15v(8): must satisfy `0 ≤ y ≤ 5`).
* `rs_indefiniteContract` (Bool, default `true`): art. 15v(1) indefinite-term employment contract.
* `rs_qualifiedEmployer` (Bool, default `true`): art. 15v(2)–(3) qualified RS-resident employer.
* `rs_treatyResident` (Bool, default `true`): art. 15v(7) RS centre-of-vital-interests & tax-treaty residency.
* `rs_sscTreatyInsured` (Bool, default `true`): ZDOSO art. 15a(2) RS & treaty social-security insured status
  (controls 70 % SSC base reduction independently of PIT).
-/

namespace RsGlobal.Y2026.Req59NewlySettled
open TaxKernel TaxKernel.Global

/-- 2026 base average monthly gross salary implied by Sl. glasnik RS 115/2025 (`293,128 / 2 = 439,692 / 3`). -/
def avgMonthlySalary26 : Int := 146564
/-- 2× average monthly salary in 2026 (`293,128` RSD/mo; published art. 15v(6), literal art. 12a(2) for para. 5). -/
def twoAvgMonthly26 : Int := 293128
/-- 3× average monthly salary in 2026 (`439,692` RSD/mo; published art. 15v(5), literal art. 12a(2) for para. 6). -/
def threeAvgMonthly26 : Int := 439692
/-- Remaining share after 70 % base reduction (3,000 / 10,000 = 30 %). -/
def reductionShareBp : Int := 3000
/-- Maximum entitlement duration in years from contract signing (ZPDG art. 15v(8)). -/
def maxYears : Int := 5
/-- Age ceiling at contract signing for Category 2 (ZPDG art. 15v(4)(2): strictly under 40). -/
def maxAgeCategory2 : Int := 40

def months : List Int := RsGlobal.Social.months
def monthOf (annual : Int) (m : Int) : Int := RsGlobal.Social.monthOf annual m

/-- 30 % of an amount (the 70 % reduction), rounded half up. -/
def thirty (x : Int) : Int := divR .halfUp (reductionShareBp * x) BP

def boolOpt (j : Lean.Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

def boolDefault (j : Lean.Json) (k : String) (d : Bool) : Bool :=
  (boolOpt j k).getD d

def intOpt (j : Lean.Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => some (numToInt n)
  | _ => none

def adultRaw (hhRaw : Lean.Json) (i : Nat) : Lean.Json :=
  (TaxKernel.K.«adults».arr hhRaw).toList.getD i Lean.Json.null

def literalArt12a2 (adultJ hhJ : Lean.Json) : Bool :=
  (boolOpt adultJ "rs_literalArt12a2").getD ((boolOpt hhJ "rs_literalArt12a2").getD false)

def category (adultJ : Lean.Json) : Int :=
  if TaxKernel.K.«rs_newlySettledCategory».int adultJ 1 == 2 then 2 else 1

/-- Monthly gross-wage threshold (strictly exceeded, «већа од») for Category 1 or 2.
When `literal` is `false`, applies the published Sl. glasnik RS 115/2025 amounts for art. 15v(5)-(6)
(Cat 1: 439,692; Cat 2: 293,128). When `literal` is `true`, applies the literal art. 12a(2) ordering
(Cat 1 / para. 5: 293,128; Cat 2 / para. 6: 439,692). -/
def monthlyThreshold (cat : Int) (literal : Bool) : Int :=
  if literal then
    if cat == 2 then threeAvgMonthly26 else twoAvgMonthly26
  else
    if cat == 2 then twoAvgMonthly26 else threeAvgMonthly26

/-- Category 2 age test (ZPDG art. 15v(4)(2): under 40 at contract signing).
Checks `rs_ageAtContract` first, then explicit JSON `"age"`, defaulting to `true` when neither is provided
(avoids treating the kernel's default `Adult.age = 40` as an explicit disqualifying age). -/
def ageOkCat2 (adultJ : Lean.Json) : Bool :=
  match intOpt adultJ "rs_ageAtContract" with
  | some a => a < maxAgeCategory2
  | none =>
    match intOpt adultJ "age" with
    | some a => a < maxAgeCategory2
    | none => true

/-- 5-year duration limit from contract signing (ZPDG art. 15v(8)). -/
def yearsOk (adultJ : Lean.Json) : Bool :=
  match intOpt adultJ "rs_yearsSinceContract" with
  | some y => 0 ≤ y && y ≤ maxYears
  | none => true

/-- All non-wage statutory conditions under ZPDG art. 15v(1)–(4), (7)–(8). -/
def nonWageConditionsOk (adultJ : Lean.Json) : Bool :=
  TaxKernel.K.«rs_newlySettled».bool adultJ &&
  boolDefault adultJ "rs_indefiniteContract" true &&
  boolDefault adultJ "rs_qualifiedEmployer" true &&
  boolDefault adultJ "rs_treatyResident" true &&
  yearsOk adultJ &&
  (if category adultJ == 2 then ageOkCat2 adultJ else true)

/-- Strict monthly wage test («већа од ... динара») across all twelve monthly allocations. -/
def wageExceedsThreshold (thr w : Int) : Bool :=
  0 < w && months.all fun m => thr < monthOf w m

/-- ZPDG art. 15v eligibility for the 70 % salary-tax base reduction. -/
def pitEligibleJ (adultJ hhJ : Lean.Json) (w : Int) : Bool :=
  nonWageConditionsOk adultJ &&
  wageExceedsThreshold (monthlyThreshold (category adultJ) (literalArt12a2 adultJ hhJ)) w

def pitEligible (c : HouseholdLine) (i : Nat) (w : Int) : Bool :=
  pitEligibleJ (adultRaw c.raw i) c.raw w

/-- ZDOSO art. 15a(1)–(2) eligibility for the 70 % EE and ER SSC base reduction.
Requires ZPDG art. 15v PIT eligibility AND RS/treaty compulsory social security insured status (art. 15a(2)). -/
def sscEligibleJ (adultJ hhJ : Lean.Json) (w : Int) : Bool :=
  pitEligibleJ adultJ hhJ w && boolDefault adultJ "rs_sscTreatyInsured" true

def sscEligible (c : HouseholdLine) (i : Nat) (w : Int) : Bool :=
  sscEligibleJ (adultRaw c.raw i) c.raw w

/-- True when a newly settled taxpayer's monthly wage falls in the `(293,128, 439,692]` band where
published Sl. glasnik RS 115/2025 art. 15v(5)-(6) and literal ZPDG art. 12a(2) give opposite eligibility. -/
def inArt12a2BandJ (adultJ : Lean.Json) (w : Int) : Bool :=
  nonWageConditionsOk adultJ &&
  wageExceedsThreshold twoAvgMonthly26 w &&
  !wageExceedsThreshold threeAvgMonthly26 w

/-- Monthly taxable salary base under ZPDG art. 15v(1) (30 % of `(g - 34,221)` less voluntary pension exemption). -/
def salaryBaseMonthNs (g pen : Int) (m : Int) : Int :=
  let penCap := if m == 1 then RsTax26.pensionExemptJan else RsTax26.pensionExemptFebDec
  let penEx := min penCap (pos pen)
  pos (thirty (pos (g - RsTax26.monthlyNonTaxable)) - penEx)

/-- Annual salary tax under ZPDG arts. 15v(1) and 16 (10 % on the 70 %-reduced monthly base). -/
def salaryTaxNsWithPen (w pen : Int) : Int :=
  if w ≤ 0 then 0 else
  sumInts (months.map fun m =>
    divR .halfUp (salaryBaseMonthNs (monthOf w m) (monthOf (pos pen) m) m * RsTax26.wageRate) BP)

/-- Annual taxable salary base under ZPDG art. 15v(1) (for `detail.taxableIncome`). -/
def salaryTaxableBaseNs (w pen : Int) : Int :=
  if w ≤ 0 then 0 else
  sumInts (months.map fun m => salaryBaseMonthNs (monthOf w m) (monthOf (pos pen) m) m)

/-- Monthly employer/employee SSC base under ZDOSO art. 15a(1): 30 % of monthly gross wage,
subject to the 2026 statutory minimum (`51,297`) and maximum (`732,820`) monthly bases (arts. 36, 41). -/
def empBaseMonthNs (floorBp? : Option Int) (g : Int) : Int :=
  RsGlobal.Social.contribBaseMonth RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 floorBp? (thirty g)

def empClampedAnnualBaseNs (floorBp? : Option Int) (w : Int) : Int :=
  if w ≤ 0 then 0 else sumInts (months.map fun m => empBaseMonthNs floorBp? (monthOf w m))

def empContribYearNs (rateBp : Int) (floorBp? : Option Int) (w : Int) : Int :=
  if w ≤ 0 then 0 else
  sumInts (months.map fun m => divR .halfUp (empBaseMonthNs floorBp? (monthOf w m) * rateBp) BP)

def statuteNote : String :=
  "; Закон о доприносима чл. 15а ст. 1-2: новонастањени обвезник (ЗПДГ чл. 15в), основица доприноса = зарада умањена за 70 %"

def anySsc (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.household.adults.zipIdx.any fun (a, i) =>
    sscEligibleJ (adultRaw g.household.raw i) g.household.raw a.wages)

/-- Per-adult 2026 employer SSC charges applying per-month 30 % bases to ZDOSO art. 15a qualifying adults only. -/
def gxHouseholdChargesNs (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let floorBp? := some ((RsGlobal.Social.workingTimeBpOf g).getD BP)
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let eligible := sscEligibleJ (adultRaw g.household.raw i) g.household.raw a.wages
    RsGlobal.Social.gxSpecs.map fun (nm, rateBp, o, st) =>
      if eligible then
        charge o nm a.wages
          (fun _ => empClampedAnnualBaseNs floorBp? a.wages)
          (fun _ => empContribYearNs rateBp floorBp? a.wages)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := st ++ statuteNote)
      else
        charge o nm a.wages
          (RsGlobal.Social.clampedAnnualBase RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 floorBp?)
          (fun _ => RsGlobal.Social.empContribYear RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 rateBp floorBp? a.wages)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := st)

/-- 2026 employer contributions family integrating ZDOSO art. 15a(1)-(2) & ZPDG arts. 12a(2), 15v(4)-(8). -/
def employer26 : Family :=
  { name := RsGlobal.Social.family26.name, covers := RsGlobal.Social.family26.covers,
    run := fun args g prev =>
      if !anySsc g then RsGlobal.Social.family26.run args g prev
      else
        gxHouseholdChargesNs g ++
        RsGlobal.Social.pensionPayerCharges RsGlobal.Social.maxMonthlyBase26 g ++
        RsGlobal.Social.gxCompanyCharges RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 g }

def art12a2Note : String :=
  "ZPDG art. 12a(2) vs art. 15v(5)-(6): art. 12a(2) pairs paras. 5 and 6 with 2x and 3x average monthly salary (293 128 and 439 692 RSD in 2026), reversing the published Sl. glasnik RS 115/2025 amounts (439 692 for para. 5 / Cat 1; 293 128 for para. 6 / Cat 2); rs_literalArt12a2 selects the literal art. 12a(2) ordering"

def sscOnlyExcludedNote : String :=
  "ZDOSO art. 15a(2): ZPDG art. 15v 70 % PIT base reduction applied, but 70 % SSC base reduction not applied because rs_sscTreatyInsured is false"

/-- Statutory notes emitted from PIT when `rs_newlySettled` triggers a threshold-discrepancy band or SSC exclusion. -/
def pitUnsupported (c : HouseholdLine) : List String :=
  let band := c.adults.zipIdx.any fun (a, i) => inArt12a2BandJ (adultRaw c.raw i) a.wages
  let sscExcl := c.adults.zipIdx.any fun (a, i) =>
    pitEligible c i a.wages && !sscEligible c i a.wages
  (if band then [art12a2Note] else []) ++
  (if sscExcl then [sscOnlyExcludedNote] else [])

/-- Statutory notes emitted at the 2026 GlobalModel level (empty unless newly settled conditions trigger). -/
def unsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else pitUnsupported g.household

-- =============================================================================
-- Statutory unit proofs (#guard)
-- =============================================================================

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 2 * avgMonthlySalary26 == twoAvgMonthly26
#guard 3 * avgMonthlySalary26 == threeAvgMonthly26

-- Threshold mapping: published Sl. glasnik RS 115/2025 vs literal ZPDG art. 12a(2)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthlyThreshold 1 false == 439692
#guard monthlyThreshold 2 false == 293128
#guard monthlyThreshold 1 true == 293128
#guard monthlyThreshold 2 true == 439692

-- Bare example (no rs_newlySettled): ineligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 35)]) Lean.Json.null 5300000 == false

-- Published Cat 1 above 439,692/mo (5,300,000/yr = 441,666..441,667/mo): eligible; PIT = 146,676
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 35), ("rs_newlySettled", Lean.Json.bool true)]) Lean.Json.null 5300000 == true
#guard salaryTaxNsWithPen 5300000 0 == 146676

-- Strict boundary checks ("већа од")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitEligibleJ (Lean.Json.mkObj [("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 1)]) Lean.Json.null (12 * 439692) == false
#guard pitEligibleJ (Lean.Json.mkObj [("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 1)]) Lean.Json.null (12 * 439693) == true
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 35), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 2)]) Lean.Json.null (12 * 293128) == false
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 35), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 2)]) Lean.Json.null (12 * 293129) == true

-- ZPDG art. 12a(2) swap band (350,000/mo = 4,200,000/yr): opposite eligibility for Cat 1 and Cat 2
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 35), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 1)]) Lean.Json.null 4200000 == false
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 35), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 1), ("rs_literalArt12a2", Lean.Json.bool true)]) Lean.Json.null 4200000 == true
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 35), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 2)]) Lean.Json.null 4200000 == true
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 35), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 2), ("rs_literalArt12a2", Lean.Json.bool true)]) Lean.Json.null 4200000 == false
#guard inArt12a2BandJ (Lean.Json.mkObj [("age", Lean.Json.num 35), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 1)]) 4200000 == true
#guard salaryTaxNsWithPen 4200000 0 == 113676

-- Category 2 age < 40 (art. 15v(4)(2)) and 5-year duration limit (art. 15v(8))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 40), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 2)]) Lean.Json.null 4200000 == false
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 42), ("rs_ageAtContract", Lean.Json.num 39), ("rs_yearsSinceContract", Lean.Json.num 4), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 2)]) Lean.Json.null 4200000 == true
#guard pitEligibleJ (Lean.Json.mkObj [("age", Lean.Json.num 42), ("rs_ageAtContract", Lean.Json.num 39), ("rs_yearsSinceContract", Lean.Json.num 6), ("rs_newlySettled", Lean.Json.bool true), ("rs_newlySettledCategory", Lean.Json.num 2)]) Lean.Json.null 4200000 == false

-- Independent ZDOSO art. 15a(2) SSC treaty-insured condition
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitEligibleJ (Lean.Json.mkObj [("rs_newlySettled", Lean.Json.bool true), ("rs_sscTreatyInsured", Lean.Json.bool false)]) Lean.Json.null 5300000 == true
#guard sscEligibleJ (Lean.Json.mkObj [("rs_newlySettled", Lean.Json.bool true), ("rs_sscTreatyInsured", Lean.Json.bool false)]) Lean.Json.null 5300000 == false

-- Employer SSC per-month 30 % base on 5,300,000/yr (132,500/mo): PIO 159,000 + Health 81,888 = 240,888
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard empContribYearNs 1000 (some BP) 5300000 == 159000
#guard empContribYearNs 515 (some BP) 5300000 == 81888

end RsGlobal.Y2026.Req59NewlySettled

-- B6 statute tests: begin (dinars; expected values from the anchored values (RsGlobal/Anchors.lean); not the model's output)
/- Newly settled persons (Закон о порезу на доходак грађана чл. 15в): the tax and contributions are reduced by 70 %, so
   30 % remains: 100 000 -> 30 000; 12 345 -> 3 703,5 -> 3 704. Category 2 requires an age under 40 when the contract is
   made: 39 eligible, 40 not; with no age given the condition is not taken as failed. -/
-- provenance: statute (ЗПДГ чл. 15в, via anchors anchor_RsGlobal_Y2026_Req59NewlySettled_reductionShareBp / _maxAgeCategory2)
#guard RsGlobal.Y2026.Req59NewlySettled.thirty 100000 == 30000
#guard RsGlobal.Y2026.Req59NewlySettled.thirty 12345 == 3704
#guard RsGlobal.Y2026.Req59NewlySettled.ageOkCat2 (Lean.Json.mkObj [("rs_ageAtContract", 39)]) == true
#guard RsGlobal.Y2026.Req59NewlySettled.ageOkCat2 (Lean.Json.mkObj [("rs_ageAtContract", 40)]) == false
#guard RsGlobal.Y2026.Req59NewlySettled.ageOkCat2 (Lean.Json.mkObj [("age", 39)]) == true
-- B6 statute tests: end
