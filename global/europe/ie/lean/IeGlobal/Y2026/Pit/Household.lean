import IeGlobal.Y2026.Pit.Model
import TaxKernel.Keys

-- Copied from the vendored 1.x `IeTax/Household.lean` by y2026/tools/pit_copy.py (namespace IeTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Canonical household → Irish return(s) → contract output

* Each adult is a person: `wages` → PAYE emoluments with PRSI Class A1; `pension` → an occupational pension (PAYE
  emoluments, no PRSI); `selfEmployment` → Case I/II profits (earned income credit, Class S, USC surcharge).
* Household `interest` (deposit interest, DIRT), `dividends` (Irish, Schedule F), `rentalIncome` (Case V),
  `capitalGains` (CGT) are split equally between two adults (`half1`/`half2`).
* `pensionContributions` (household total): given first to adult 1 up to that adult's age-related limit, the rest
  to adult 2 (the household's choice; relief is not transferable).
* `charitable`: no effect. Since 2013 relief on donations under s. 848A goes to the charity, not the donor.
* Children under 18 are qualified children (child benefit, WFP, s. 462B, s. 466A, s. 188(2A)).
* Extra input fields: `ieShare1` (percent of investment income and gains held by adult 1), `ieDirector` (adult 1
  is a proprietary director paid `wages` by their own company).
* Options: `--joint` (married: joint assessment only), `--single` (married: each spouse single); `--oecd` = the
  OECD's conventions (`--prsi41`: PRSI 4.1 % all year; `--wfp-exact`: WFP weekly rate not rounded up).
Output money in whole euros (half up from cents); the cents are in `detail`.
-/

namespace IeTax26
open TaxKernel Lean

def toCents (x : Int) : Int := 100 * x
def euros (c : Int) : Int := divR .halfUp c 100

/-- Declared SI312/1996 art.88 employment, all represented wages for the year.
Concurrent-job, short-time, birth/pension and subsidiary-employment conditions
are caller facts; absent/false leaves ordinary employment contributions active. -/
def prsiClassJEmployment (c : HouseholdLine) (i : Nat) : Bool :=
  if c.year != 2025 && c.year != 2026 then false else
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  ((adults[i]?.getD Json.null).getObjValAs? Bool "iePrsiClassJ").toOption.getD false

/-- Actual annual taxable OPF received; no award or amount is inferred.
TCA19/983/984/472: Schedule E and eligible employee-credit emoluments.
USC531AM(1)(a)(I), SI312/1996 art.50A(b): excluded from USC/PRSI.
Receipt asserts SWCA173 entitlement; only this benefit type, years2025/2026. -/
def oneParentFamilyPayment (c : HouseholdLine) (i : Nat) : Int :=
  if c.year != 2025 && c.year != 2026 then 0 else
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  pos (((adults[i]?.getD Json.null).getObjValD TaxKernel.K.«ieOneParentFamilyPayment».name).getInt?.toOption.getD 0)

/-- The Class J flag declares eligibility but does not identify the statutory basis.
No eligibility is inferred from annual pay, including below the weekly-pay boundary. -/
def classJUnsupported (c : HouseholdLine) : List String :=
  if c.adults.zipIdx.any (fun (_, i) => prsiClassJEmployment c i) then
    ["Class J statutory basis not represented (S.I.312/1996 art.88(1)): pension/age, subsidiary employment (art.89 and Schedule C), employment of inconsiderable extent (arts.90,91,95), or prescribed course (SWCA71(10)). Results are conditional on the declared qualification. Annual pay does not establish weekly aggregate earnings, concurrent employment or systematic short-time conditions."] else []

/-- TCA466A current-care facts apply to 2022-2026; prior-credit retention remains 2025/2026. The status asserts
care, a qualifying dependent other than the partner, residence/proximity,
sole claim and joint assessment. Neither wages nor child count proves these.
The one-year s.466A(7) history is an actual previous credit, not an inferred award. -/
def homeCarerStatus (c : HouseholdLine) : String :=
  -- FA2000s12/TCA466A(1)-(2): the same actual-care declaration for each represented year.
  if c.year < 2022 || c.year > 2026 then "" else
  let s := (c.str? "ieHomeCarerStatus").getD ""
  if s == "qualified" || s == "notQualified" then s else ""

def homeCarerSpouse (c : HouseholdLine) : Option Nat :=
  if homeCarerStatus c != "qualified" then none else
  match c.int? "ieHomeCarerSpouse" with
  | some 0 => some 0
  | some 1 => some 1
  | _ => none

def homeCarerPreviousCredit (c : HouseholdLine) : Int :=
  if homeCarerStatus c != "qualified" || (homeCarerSpouse c).isNone then 0
  else if (c.str? "ieHomeCarerPreviousCreditMethod").getD "" != "ordinary" then 0
  else pos ((c.int? "ieHomeCarerPreviousCreditCents").getD 0)

def homeCarerUnsupported (c : HouseholdLine) (r : HHResult) : List String :=
  if c.year < 2022 || c.year > 2026 then [] else
  let status := homeCarerStatus c
  if status == "notQualified" then []
  else if status == "qualified" then
    (if (homeCarerSpouse c).isNone || c.adults.length != 2 || !c.married then
      ["Home-carer credit (TCA466A): declared qualification needs a designated carer0/1 and a jointly assessed couple; no credit is granted on incomplete facts."] else
      ["Home-carer credit (TCA466A): current care, qualifying dependent other than the partner, residence/proximity, sole claim and joint assessment are declared facts, not independently established. The named carer's represented taxable income and interest determine the taper; Carer's Benefit/Allowance and other exempt income must not be entered as taxable earnings. PreviousCreditCents is the actual immediately preceding credit; only declared ordinary previous method permits one-year retention. Other missing income and care facts are not reconstructed."])
    ++ (if (c.int? "ieHomeCarerPreviousCreditCents").getD 0 > 0 &&
          (c.str? "ieHomeCarerPreviousCreditMethod").getD "" == "" then
      ["Home-carer previous-credit method is unknown: s.466A(7) retention is not granted without ordinary previous-year history; current-year ordinary credit remains available."] else [])
  else if r.itParts.any (fun t => t.homeCarer > 0) then
    ["Home-carer statutory qualification is not represented (TCA466A(1)-(5)): this conditional sole-earner estimate assumes a qualifying child and the lower-income partner as carer. Actual care, residence/proximity and sole claim are not established by wages or child count. Supply ieHomeCarerStatus and ieHomeCarerSpouse; ordinary tax remains computed."]
  else []

/-- Actual business capital allowances already deducted from represented Case I/II
profits, whole EUR. Missing/negative is unknown; zero asserts none. -/
def businessCapitalAllowances (c : HouseholdLine) (i : Nat) : Option Int :=
  if c.year != 2025 && c.year != 2026 then none else
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  match ((adults[i]?.getD Json.null).getObjValD TaxKernel.K.«iePrsiBusinessCapitalAllowances».name).getInt?.toOption with
  | some amount => if amount ≥ 0 then some (toCents amount) else none
  | none => none

/-- Ordinary business qualification is conditional on unrepresented exceptions.
The threshold includes earnings and adds back actual business capital allowances. -/
def classSBusinessUnsupported (c : HouseholdLine) : List String :=
  if c.year != 2025 && c.year != 2026 then [] else
  if c.adults.any (fun a => a.selfEmployment > 0) then
    ["Class S business qualification (SWCA20/21, Schedule1 Part3 paras3/4; SI312/1996 art.92): ordinary wages and occupational pensions count toward the EUR5,000 threshold, but only represented reckonable income is charged. Actual business capital allowances already deducted from profits can be supplied per adult; absent/invalid amounts are unknown, so a below-threshold result may change. Ordinary insurance, residence and absence of prescribed-relative, pre-retirement or special-employment exceptions are conditional. Post-pensionable-age Class S requires separate actual birth-year and State-pension-award facts; without valid facts the age66 stop remains conditional. WFP excludes Class S contributions from its statutory deductions; allocation of income tax to Schedule E and claim-period income remain conditional. Zero/loss business with deductions and PAYE-director timing require further facts."] else []

def aggregateCapitalGainsUnsupported (c : HouseholdLine) : List String :=
  if c.year == 2026 && c.capitalGains > 0 then
    ["2026 aggregate capital gains (household capitalGains): TCA 1997 s. 28(3) 33 % for disposals to 6.10.2026, 31 % for disposals on or after 7.10.2026 (Financial Resolution No. 3 of 6.10.2026; Finance (No. 2) Bill 2026 s. 41); the aggregate takes the rate of the line's \"date\" (undated: 33 %, the event date 1 July). Gains made on both sides of 7.10.2026 need disposal records with their dates; asset type and relief facts are not modelled."] else []

/-- gfr1b (2026-11-30): TCA 1997 s. 1032 (Revenue Notes for Guidance, Part 45, Finance Act 2025 edition): "In general,
non-resident individuals are not entitled to any of the normal personal allowances, deductions and reliefs (as set out
in the table to section 458)"; s. 1032(2): a portion, "determined by the ratio of Irish sourced income to total income",
where the individual is "an Irish citizen", "an EU citizen or a UK citizen" (or non-resident for health reasons, or
within section 10 of the Aliens Act 1935: not read); s. 1032(3): "In the case of an EU resident or a UK resident all
personal allowances, reliefs, etc. are available if the Irish sourced income is 75% or more of the total income".
All income this model reads is Irish, so the portion is the whole: an adult declared non-resident (`resident` or
`taxResident` false) loses every credit only when neither the `nationality` (or `national` true) nor the
`residenceCountry` (ISO alpha-2) is Irish, an EU state's or the UK's. -/
def ieNoCredits (c : HouseholdLine) (i : Nat) : Bool :=
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  let a := adults[i]?.getD Json.null
  let nr := (a.getObjValAs? Bool "resident").toOption == some false ||
    (a.getObjValAs? Bool "taxResident").toOption == some false
  let up (k : String) : String := ((a.getObjValAs? String k).toOption.getD "").toUpper
  let euUk := ["IE", "AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "EL", "HU", "IT", "LV",
    "LT", "LU", "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE", "GB", "UK"]
  let s1032 := (a.getObjValAs? Bool "national").toOption == some true || euUk.contains (up "nationality") ||
    euUk.contains (up "residenceCountry")
  nr && !s1032

/-- Actual birth year, only for the researched rule years. -/
def prsiBirthYear (c : HouseholdLine) (i : Nat) : Option Nat :=
  if c.year != 2025 && c.year != 2026 then none else
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  match ((adults[i]?.getD Json.null).getObjValD TaxKernel.K.«iePrsiBirthYear».name).getInt?.toOption with
  | some birth => if birth > 0 && birth ≤ (c.year : Int) then some birth.toNat else none
  | none => none

/-- Explicit false asserts no contributory State-pension award before or during
the full represented year. Unknown and mid-year transitions are not reconstructed. -/
def statePensionContributoryAwarded (c : HouseholdLine) (i : Nat) : Option Bool :=
  if c.year != 2025 && c.year != 2026 then none else
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  ((adults[i]?.getD Json.null).getObjValAs? Bool "ieStatePensionContributoryAwarded").toOption

def continuingPrsiUnsupported (c : HouseholdLine) : List String :=
  if c.year != 2025 && c.year != 2026 then [] else
  if c.adults.any (fun a => a.age ≥ 66 && (a.wages > 0 || a.selfEmployment > 0 ||
      c.interest > 0 || c.dividends > 0 || c.rentalIncome > 0)) then
    ["Post-pensionable-age PRSI (SWCA12/20, SWMPA2023 ss.30/32): actual iePrsiBirthYear and explicit ieStatePensionContributoryAwarded=false establish birth on/after1January1958 and no award before or during the represented year; integer age must agree with birth year. Ordinary Class A and positive Case I/II Class S continue under70. Insurance/employment exceptions and full-year status are declared, not independently established. Missing, inconsistent or awarded facts retain a conditional age66 stop. Pure unearned-income classification, PAYE-director timing and mid-year awards require further inputs."] else []

/-- A declared non-Class-A employment is outside this selected component
comparison. Historical statutory Class J eligibility is not established. -/
def euromodPrsiClassJ (c : HouseholdLine) (i : Nat) (args : List String) : Bool :=
  if !(args.contains "--euromod-prsi") || c.year < 2022 || c.year > 2025 then false else
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  ((adults[i]?.getD Json.null).getObjValAs? Bool "iePrsiClassJ").toOption.getD false

/-- Actual full eligibility under TCA531AN(3), at some point in the year.
This is not a GP-only card, an income-derived HSE decision or a partner's card.
Only the researched2025/2026 rule years accept this optional boolean fact. -/
def uscFullMedicalCardEligible (c : HouseholdLine) (i : Nat) : Option Bool :=
  if c.year != 2025 && c.year != 2026 then none else
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  ((adults[i]?.getD Json.null).getObjValAs? Bool "ieUscFullMedicalCardEligible").toOption

def uscMedicalCardUnsupported (c : HouseholdLine) : List String :=
  if c.year != 2025 && c.year != 2026 then [] else
  ["USC full medical-card eligibility (TCA531AN(3)): adult.ieUscFullMedicalCardEligible=true declares full eligibility under HealthAct1970 sections45/45A or Regulation883/2004 at some point in the represented year, not merely a GP visit card. HSE means, residence, dependency and EU entitlement are not calculated. Unknown/invalid facts give no medical-card reduction; an adult's eligibility is not transferred to a partner. Reduced rates apply for the whole year only while the represented aggregate USC income does not exceed EUR60000. Above that limit ordinary USC applies. Week53/extra-pay-date band expansion under531AN(5)-(8) requires actual payment facts and is not represented."]

/-- An actual valid TCA473B claim and its qualifying annual payments, cents.
The amount excludes subsidies/reimbursement, services, repairs and deposits,
and is apportioned to the represented year. Qualification is not inferred. -/
def rentQualifyingPayments (c : HouseholdLine) (i : Nat) : Option Int :=
  if c.year != 2025 && c.year != 2026 then none else
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  let adult := adults[i]?.getD Json.null
  if (adult.getObjValAs? Bool "ieRentTaxCreditClaimValid").toOption != some true then none else
  match (adult.getObjValD TaxKernel.K.«ieRentQualifyingPaymentsCents».name).getInt?.toOption with
  | some amount => if amount ≥ 0 then some amount else none
  | none => none

def rentTaxCreditUnsupported (c : HouseholdLine) : List String :=
  if c.year != 2025 && c.year != 2026 then [] else
  ["Rent tax credit (TCA473B): actual adult.ieRentTaxCreditClaimValid=true plus nonnegative integer ieRentQualifyingPaymentsCents declares a valid claim and annual qualifying payments. No credit is inferred from rentalIncome, rent costs or unknown/invalid facts. The declaration asserts a State dwelling, qualifying residence/work/course use, a registered tenancy or landlord-consented qualifying licence, no excluded public/approved landlord or supported-tenant status, applicable relative restrictions, no s.836/114 double relief, and claim/evidence compliance. Child-course claims also require the statutory age/course/relationship conditions. Payments exclude reimbursement/subsidy, services, repairs and deposits and are apportioned to this year. These legal and payment facts are not independently computed. Joint assessment aggregates the partners' qualifying payments with one joint cap; single assessments have individual caps. The credit reduces only income tax after other credits/reliefs, never USC/PRSI or DIRT, and cannot exceed remaining ordinary income tax."]

def mkHH (c : HouseholdLine) (args : List String := []) : HH :=
  let n := c.adults.length
  -- extra field "ieShare1": percent of interest, dividends, rent and gains held by adult 1 (default: equal halves)
  let sh (x : Int) (i : Nat) : Int :=
    if n == 2 then
      match c.int? "ieShare1" with
      | some k => let a := x * (max 0 (min 100 k)) / 100; if i == 0 then a else x - a
      | none => if i == 0 then half1 x else half2 x
    else x
  let dir := (c.bool? "ieDirector").getD false
  -- model review, 2 Dec 2026 (BL-IE-07). Household `ieNonDepositInterest`: the part of `interest` that is not deposit
  -- interest of a relevant deposit taker (interest on bonds, government securities and loans). It is not "relevant
  -- interest" (TCA 1997 s. 256 (1)), so no DIRT is deducted and s. 261 (c) does not make it a final liability: it is
  -- charged under Schedule D Case III / IV (s. 18 (2)) at the person's marginal rates, is relevant income for USC
  -- (s. 531AM (1) (b): only deposit interest under DIRT is left out) and unearned income for PRSI. The model taxes
  -- it with the Schedule F income of the person, which bears exactly those charges. Foreign deposit interest
  -- (s. 267M, the DIRT rate on assessment) stays in `interest`.
  let ndi : Int := min (pos c.interest) (pos ((c.int? "ieNonDepositInterest").getD 0))
  let base := c.adults.zipIdx.map fun (a, i) =>
    ({ age := a.age, wages := toCents a.wages, pension := toCents a.pension, se := toCents a.selfEmployment,
       dividends := toCents (sh (c.dividends + ndi) i), rent := toCents (sh c.rentalIncome i),
       interest := toCents (sh (c.interest - ndi) i), gains := toCents (sh c.capitalGains i),
       cgtDate := TaxKernel.K.«date».str c.raw,  -- Y2026 (MQ3): the line's date sets the s. 28(3) rate (cgtRateOn)
       director := dir && i == 0, prsiClassJ := prsiClassJEmployment c i || euromodPrsiClassJ c i args,
       oneParentPayment := toCents (oneParentFamilyPayment c i),
       prsiRuleYear := c.year, prsiBusinessCapitalAllowances := businessCapitalAllowances c i,
       prsiBirthYear := prsiBirthYear c i,
       statePensionContributoryAwarded := statePensionContributoryAwarded c i,
       uscFullMedicalCardEligible := uscFullMedicalCardEligible c i,
       rentQualifyingPayments := rentQualifyingPayments c i, noCredits := ieNoCredits c i } : Person)
  -- pension contributions: adult 1 up to the limit, the rest to adult 2
  let pc := toCents (pos c.pensionContributions)
  let limit (p : Person) : Int := pensionPct p.age * min (pos (p.wages + p.se)) pensionEarningsCap / BP
  let persons := match base with
    | [p] => [{ p with contrib := pc }]
    | [p1, p2] =>
      let c1 := min pc (limit p1)
      [{ p1 with contrib := c1 }, { p2 with contrib := pc - c1 }]
    | l => l
  { persons, married := c.married && n == 2, kids := c.childrenUnder 18,
    homeCarerStatus := homeCarerStatus c, homeCarerSpouse := homeCarerSpouse c,
    homeCarerPreviousCredit := homeCarerPreviousCredit c, homeCarerRuleYear := c.year }

def itJson (r : ITResult) : Json := Json.mkObj ([
  ("option", Json.str r.option), ("taxableIncome", toJson (euros r.taxable)), ("standardRateBand", toJson (euros r.band)),
  ("grossTaxCents", toJson r.grossTax), ("creditsCents", toJson r.credits), ("homeCarerCreditCents", toJson r.homeCarer),
  ("incomeTaxCents", toJson r.tax)] ++
  (if r.rentCredit > 0 then [("rentTaxCreditCents", toJson r.rentCredit)] else []))

/-- SWCA 2005 s. 227; S.I. 142/2007 art. 175, substituted by S.I. 447/2012 art. 6(b),
with S.I. 634/2019 art. 5: 38 paid employee hours per fortnight, employment expected to continue
at least three months; listed employment programmes are excluded. Minutes preserve fractional hours. -/
def wfpEmploymentDeclared (c : HouseholdLine) : Bool :=
  let adults := match c.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok v => v.getArr?.toOption.getD #[]
    | .error _ => #[]
  adults.any fun a =>
    (a.getObjVal? TaxKernel.K.«employmentMinutesPerFortnight».name).isOk ||
    (a.getObjVal? TaxKernel.K.«employmentExpectedMonths».name).isOk ||
    (a.getObjVal? TaxKernel.K.«employmentProgramme».name).isOk

def wfpEmploymentEligible (c : HouseholdLine) : Bool :=
  let adults := match c.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok v => v.getArr?.toOption.getD #[]
    | .error _ => #[]
  let count (a : Json) (k : String) : Nat := (a.getObjValD k).getNat?.toOption.getD 0
  let excluded : List String := ["workPlacement", "communityEmployment", "ruralSocial", "youthEmploymentSupport", "tus"]
  let minutes := adults.toList.zipIdx.foldl (fun n (a, i) =>
    let wage := (c.adults[i]?.getD default).wages
    let programme := (a.getObjValD TaxKernel.K.«employmentProgramme».name).getStr?.toOption.getD "none"
    if wage > 0 && count a "employmentExpectedMonths" >= 3 && !excluded.contains programme then
      n + count a "employmentMinutesPerFortnight"
    else n) 0
  minutes >= 2280

def euromodPrsiUnsupported (args : List String) (c : HouseholdLine) : List String :=
  if !(args.contains "--euromod-prsi") then [] else
  if c.year < 2022 || c.year > 2025 then
    [s!"EUROMOD PRSI comparison: published system for {c.year} unread; ordinary PRSI and other selected readings retained."]
  else
    ["EUROMOD PRSI comparison: published JRC J2.0+ employee Class A component for twelve ordinary employment months, fixed365/7 weeks, flat published rate and age16 through66 inclusive. This age rule does not establish statutory post66 insurance. Declared Class J/director exclusions remain conditional; the Class J statutory basis is not represented. Partial employment years, wage subsidies and public-sector insurance classes are outside this comparison. Other taxes, Class S and benefits retain their existing calculations; WFP net income uses the selected employee contribution."]

/-- Actual declaration of the published `IsInEducation` predicate. The optional
comparison scenario flag supplies missing older-child declarations only;
explicit false/invalid values are never overridden. No education is inferred. -/
def euromodChildEducation (c : HouseholdLine) (i : Nat) (args : List String) : Option Bool :=
  let children := (c.raw.getObjValD TaxKernel.K.«children».name).getArr?.toOption.getD #[]
  let child := children[i]?.getD Json.null
  match child.getObjVal? TaxKernel.K.«ieEuromodIsInEducation».name with
  | .ok _ => (child.getObjValAs? Bool "ieEuromodIsInEducation").toOption
  | .error _ => if args.contains "--euromod-children-in-education" then some true else none

/-- Published JRC J2.0+ `bch_s` core component, separately from actual benefits.
IE_2022/2023: `140#m * (13/12)`; IE_2024: `140#m * (14/12)`;
IE_2025: `140#m * (54/52)`. `#m` is monthly, annualized by12.
Source dependent-child condition: under16, or IsInEducation and under18
in2022/23, under19 in2024/25. Separate2023 `bch_lump_s` is excluded.
Source family/award scope and immutable source hash: owner LAW_NOTES. -/
def euromodChildCore (c : HouseholdLine) (args : List String) : Option Int :=
  if c.year < 2022 || c.year > 2025 || c.adults.isEmpty || c.adults.length > 2 then none else
  let ageLimit : Nat := if c.year ≤ 2023 then 18 else 19
  let count : Option Nat := c.children.zipIdx.foldl (fun total (child, i) =>
    match total with
    | none => none
    | some n =>
      if child.age < 16 then some (n + 1)
      else if child.age ≥ ageLimit then some n
      else match euromodChildEducation c i args with
      | some true => some (n + 1)
      | some false => some n
      | none => none) (some 0)
  match count with
  | none => none
  | some n =>
    if n > 99 then none else
    let amount := if c.year == 2025 then divR .halfUp (12 * 14000 * 54 * (n : Int)) 52
      else (if c.year == 2024 then 14 else 13) * 14000 * (n : Int)
    some amount

def euromodChildCoreUnsupported (args : List String) (c : HouseholdLine) : List String :=
  if !(args.contains "--euromod-child-core") then [] else
  if c.year < 2022 || c.year > 2025 then
    [s!"EUROMOD child core comparison: published system for {c.year} unread; no comparison component emitted; actual benefits unchanged."]
  else
    ["EUROMOD child core comparison: euromodChildCoreCents is the published JRC J2.0+ bch_s component only, excluding separate bch_lump_s. It does not replace statutory childBenefitCents or benefits. The child list declares dependants in the represented one/two-adult family; parent links, residence, multiple births and partial-year awards are outside this comparison. Children16 or older require actual ieEuromodIsInEducation or the explicit --euromod-children-in-education scenario declaration; explicit false/invalid declarations are never overridden. Published age limits are under18 in2022/23, under19 in2024/25. The comparison covers at most99 qualifying children. The scenario flag applies only where the older-child predicate is needed; no education is inferred from age."] ++
    (if (euromodChildCore c args).isNone then
      ["EUROMOD child core comparison: older-child education unknown/invalid or family outside represented scope; no comparison component emitted."] else [])

/-- Published JRC J2.0+ `tscer_s` ordinary twelve-month wage profile.
Rates: IE_2022/23/24 `0.088`, `0.1105`, ClassJ `0.005`;
IE_2025 `0.089`, `0.1115`, ClassJ `0.006`. Weekly upper band410/441/527;
ClassA age16..66 and base>38#w; ClassJ age<=66 with base<38#w,
or age>66 with positive employment. Source comparison, not insurance proof.
DefPeriod weekly conversion365/7; FunSchedCalc simple_prog advances to
the next band at equality (`if (b.upLim > baseVal) break`). -/
def euromodEmployerNumerator (year age : Nat) (annualWages : Int) : Int :=
  let wages := toCents (pos annualWages)
  let weeklyNumerator := 7 * wages
  if (age > 66 && wages > 0) || (age ≤ 66 && weeklyNumerator < 365 * 3800) then
    wages * (if year == 2025 then 60 else 50)
  else if age ≥ 16 && age ≤ 66 && weeklyNumerator > 365 * 3800 then
    let threshold : Int := if year == 2025 then 52700 else if year == 2024 then 44100 else 41000
    let rate : Int := if weeklyNumerator ≥ 365 * threshold then
      (if year == 2025 then 1115 else 1105) else (if year == 2025 then 890 else 880)
    wages * rate
  else 0

/-- Separate published employer component on represented household wages.
No company payroll, actual insurance class or fund entitlement is inferred. -/
def euromodEmployer (c : HouseholdLine) : Option Int :=
  if c.year < 2022 || c.year > 2025 || c.adults.isEmpty || c.adults.length > 2 then none else
  some (divR .halfUp (sumL (c.adults.map fun a => euromodEmployerNumerator c.year a.age a.wages)) 10000)

def euromodEmployerUnsupported (args : List String) (c : HouseholdLine) : List String :=
  if !(args.contains "--euromod-employer") then [] else
  if c.year < 2022 || c.year > 2025 then
    [s!"EUROMOD employer comparison: published system for {c.year} unread; no comparison field; actual employer charges unchanged."]
  else
    ["EUROMOD employer comparison: euromodEmployerCents is the published JRC J2.0+ tscer_s component on represented household wages for twelve ordinary employment months, fixed365/7 weeks and the published flat rates. Its Class A/J age and pay predicates are calculator choices, not proof of statutory insurance or National Training Fund eligibility. Actual Class J/director/fund declarations do not change this published profile and remain relevant to the separate actual charges. Company payroll, partial employment years, wage subsidies and other insurance classes are outside this comparison. No extra levy is added to the published component. Actual taxes, benefits and all preceding comparison components are unchanged."] ++
    (if (euromodEmployer c).isNone then
      ["EUROMOD employer comparison: household outside the represented one/two-adult profile; no comparison field emitted."] else [])

def outOf (args : List String) (c : HouseholdLine) : Out :=
  let h := mkHH c args
  let childCore := if args.contains "--euromod-child-core" then euromodChildCore c args else none
  let employerProfile := if args.contains "--euromod-employer" then euromodEmployer c else none
  let el : Election := if args.contains "--joint" then .jointOnly else if args.contains "--single" then .singleOnly
    else .best
  let rd : Reading := { prsiFlat41 := args.contains "--oecd" || args.contains "--prsi41",
                        wfpExact := args.contains "--oecd" || args.contains "--wfp-exact",
                        wfpNoMinimum := args.contains "--wfp-nomin",
                        prsiFirstRate := args.contains "--prsi-first-rate",
                        euromodPrsi := args.contains "--euromod-prsi" }
  let y := ypFor c.year
  let r0 := hhCalc h el rd y
  let wfpDeclared := wfpEmploymentDeclared c
  let wfpHasWages := c.adults.any (fun a => a.wages > 0)
  let r := if c.year < 2025 || (if wfpDeclared then wfpEmploymentEligible c else wfpHasWages) then r0 else
    { r0 with wfpWeekly := 0, wfp := 0 }
  -- Fuel Allowance with Working Family Payment (Budget 2026; DSP 4 March 2026; gov.ie/FuelAllowance): €38 a week,
  -- backdated to January 2026; 17 weeks of the 2025/26 season (w/c 5 January to the week ending 1 May, the season
  -- extended by four weeks for all recipients) and 14 of the 2026/27 season (w/c 28 September to 28 December) fall in
  -- 2026: 31 weeks. WFP recipients meet the means test.
  -- One-Parent Family Payment is on the same list of qualifying payments (gov.ie Fuel Allowance page, read 2 Dec 2026:
  -- "You may qualify for a Fuel Allowance if you are getting: ... One-Parent Family Payment ... Working Family Payment";
  -- "Only one Fuel Allowance is paid to each household"): a household with a declared One-Parent Family Payment gets
  -- the same 31 weeks, once.
  let fuelWfp : Int := if c.year == 2026 && (r.wfpWeekly > 0 || r.oneParentPayment > 0) && !args.contains "--oecd" then 31 * 3800 else 0
  let uns := (if c.charitable > 0 then ["charitable: no donor relief (TCA s. 848A relief goes to the charity)"] else [])
    ++ [(if c.year == 2025 || c.year == 2026 then "Rent tax credit (TCA473B): valid claim and actual annual qualifying payments are required; no credit inferred from missing facts." else "medical card (USC s. 531AN(3)) and rent tax credit (s. 473B) not in the household contract"),
        "PRSI on unearned income: Class S with EUR 650 minimum (SWCA ss. 20-21), or Ch. 5B percentage rate without EUR 650 minimum for employed/pensioner contributors without Case I/II income (SWCA ss. 30E-30F)",
        (if c.year < 2025 || !wfpDeclared then "WFP: 38 hours a fortnight and >= 3 months non-excluded employee work assumed when wages > 0 and employmentMinutesPerFortnight/employmentExpectedMonths/employmentProgramme are omitted; assessed on this year's income (in law: at claim, fixed 52 weeks)" else "WFP: declared employmentMinutesPerFortnight (at least 2280 combined), employmentExpectedMonths (at least 3) and employmentProgramme enforced per SWCA 2005 s. 227 and S.I. 142/2007 art. 175. Income is assessed for this year (in law: at claim, fixed 52 weeks)."),
        "DIRT refund to over-65s (s. 267) not modelled"]
    ++ (if c.year == 2023 || c.year == 2024 then
      ["Ordinary child benefit assumes continuous entitlement for each included child throughout the year. The 2023 June EUR100 and December double payment, and the 2024 November/December double payments, are included. Partial-year eligibility, multiple-birth rates and the separate s.221B payment are not represented; the 2022 extra payment remains unread."] else [])
    -- Y2026 (builder 2)
    ++ (if c.year = 2026 then ["2026: ordinary self-assessment Class S uses SWCA s.38BA annual month weighting. PAYE-director and mixed-base contributions retain the 2025 calculation pending timing inputs; age, birth-date and State-pension exceptions require further facts."] else [])
    ++ (if c.year < 2022 || (c.year > 2025 && c.year != 2026) then [s!"tax year {c.year} not modelled: computed with the {y.year} parameters"] else [])
  Out.make c "IE" "EUR" (euros r.it) (surtaxes := [("USC", euros r.usc), ("capitalGainsTax", euros r.cgt)])
    (employeeSocial := euros (r.prsiA + r.prsiS)) (benefits := euros (r.cb + r.wfp + r.oneParentPayment + fuelWfp))
    (detail := [Out.dStr "taxYear" (toString y.year), Out.dStr "assessment" r.assessment,
      Out.d "taxableIncome" (euros (sumL (r.itParts.map (·.taxable)))),
      Out.d "taxBeforeCredits" (euros (sumL (r.itParts.map (·.grossTax)))),
      Out.d "incomeTaxCents" r.it, Out.d "dirtCents" r.dirt, Out.d "uscCents" r.usc,
      ("uscEachCents", toJson r.uscEach),
      Out.d "prsiClassA1Cents" r.prsiA, Out.d "prsiClassSCents" r.prsiS, Out.d "cgtCents" r.cgt,
      Out.d "childBenefitCents" r.cb, Out.d "wfpWeeklyCents" r.wfpWeekly, Out.d "wfpCents" r.wfp, Out.d "fuelAllowanceCents" fuelWfp,
      Out.d "familyIncomeWeeklyCents" r.familyIncomeWeekly,
      Out.d "jointAssessmentTaxCents" r.jointTax, Out.d "singleAssessmentTaxCents" r.singleTax,
      ("returns", Json.arr (r.itParts.map itJson).toArray)] ++
      (if sumL (r.itParts.map (·.rentCredit)) > 0 then
        [Out.d "rentTaxCreditCents" (sumL (r.itParts.map (·.rentCredit)))] else []) ++
      (if r.oneParentPayment > 0 then [Out.d "oneParentFamilyPaymentCents" r.oneParentPayment] else []) ++
       (match childCore with | some amount => [Out.d "euromodChildCoreCents" amount] | none => []) ++
       (match employerProfile with | some amount => [Out.d "euromodEmployerCents" amount] | none => []))
    (unsupported := uns ++ (if c.adults.zipIdx.any (fun (_, i) => ieNoCredits c i) then
        ["non-resident adult with no s. 1032(2)/(3) claim (no Irish/EU/UK nationality or EU/UK residenceCountry): no personal tax credits (TCA 1997 s. 1032); applied on single assessment only, joint assessment unchanged; the s. 188 age exemption, DIRT on a non-resident's deposits (s. 263 declaration) and DWT on dividends not changed"] else []) ++
      rentTaxCreditUnsupported c ++ uscMedicalCardUnsupported c ++ euromodEmployerUnsupported args c ++ euromodChildCoreUnsupported args c ++ euromodPrsiUnsupported args c ++ classJUnsupported c ++ continuingPrsiUnsupported c ++ classSBusinessUnsupported c ++ aggregateCapitalGainsUnsupported c ++ homeCarerUnsupported c r ++ (if r.oneParentPayment > 0 then
      ["One-Parent Family Payment is the declared actual annual taxable payment, included in benefits and income tax, excluded from USC/PRSI. Award eligibility and rate are not computed. WFP retains its annual-income convention; claim-date and fixed-award changes require further inputs."] else []))

def country : Country :=
  { code := "IE", name := "Ireland", currency := "EUR", year := "2022-2025", compute := outOf [],
    computeWith := outOf }

end IeTax26
