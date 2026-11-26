import IeGlobal.Y2026.Pit.Model

-- Copied from the vendored 1.x `IeTax/Household.lean` (namespace IeTax26); only the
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
def prsiClassJEmployment (c : Canon) (i : Nat) : Bool :=
  if c.year != 2025 && c.year != 2026 then false else
  let adults := (c.raw.getObjValD "adults").getArr?.toOption.getD #[]
  ((adults[i]?.getD Json.null).getObjValAs? Bool "iePrsiClassJ").toOption.getD false

/-- Actual annual taxable OPF received; no award or amount is inferred.
TCA19/983/984/472: Schedule E and eligible employee-credit emoluments.
USC531AM(1)(a)(I), SI312/1996 art.50A(b): excluded from USC/PRSI.
Receipt asserts SWCA173 entitlement; only this benefit type, years2025/2026. -/
def oneParentFamilyPayment (c : Canon) (i : Nat) : Int :=
  if c.year != 2025 && c.year != 2026 then 0 else
  let adults := (c.raw.getObjValD "adults").getArr?.toOption.getD #[]
  pos (((adults[i]?.getD Json.null).getObjValD "ieOneParentFamilyPayment").getInt?.toOption.getD 0)

/-- The Class J flag declares eligibility but does not identify the statutory basis.
No eligibility is inferred from annual pay, including below the weekly-pay boundary. -/
def classJUnsupported (c : Canon) : List String :=
  if c.adults.zipIdx.any (fun (_, i) => prsiClassJEmployment c i) then
    ["Class J statutory basis not represented (S.I.312/1996 art.88(1)): pension/age, subsidiary employment (art.89 and Schedule C), employment of inconsiderable extent (arts.90,91,95), or prescribed course (SWCA71(10)). Results are conditional on the declared qualification. Annual pay does not establish weekly aggregate earnings, concurrent employment or systematic short-time conditions."] else []

/-- TCA466A facts apply to the two researched rule years. The status asserts
care, a qualifying dependent other than the partner, residence/proximity,
sole claim and joint assessment. Neither wages nor child count proves these.
The one-year s.466A(7) history is an actual previous credit, not an inferred award. -/
def homeCarerStatus (c : Canon) : String :=
  if c.year != 2025 && c.year != 2026 then "" else
  let s := (c.str? "ieHomeCarerStatus").getD ""
  if s == "qualified" || s == "notQualified" then s else ""

def homeCarerSpouse (c : Canon) : Option Nat :=
  if homeCarerStatus c != "qualified" then none else
  match c.int? "ieHomeCarerSpouse" with
  | some 0 => some 0
  | some 1 => some 1
  | _ => none

def homeCarerPreviousCredit (c : Canon) : Int :=
  if homeCarerStatus c != "qualified" || (homeCarerSpouse c).isNone then 0
  else if (c.str? "ieHomeCarerPreviousCreditMethod").getD "" != "ordinary" then 0
  else pos ((c.int? "ieHomeCarerPreviousCreditCents").getD 0)

def homeCarerUnsupported (c : Canon) (r : HHResult) : List String :=
  if c.year != 2025 && c.year != 2026 then [] else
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
    ["Home-carer statutory qualification is not represented (TCA466A(1)-(5)): this conditional estimate assumes a qualifying child and the lower-income partner as carer. Actual care, residence/proximity and sole claim are not established by wages or child count. Supply ieHomeCarerStatus and ieHomeCarerSpouse; ordinary tax remains computed."]
  else []

/-- Actual business capital allowances already deducted from represented Case I/II
profits, whole EUR. Missing/negative is unknown; zero asserts none. -/
def businessCapitalAllowances (c : Canon) (i : Nat) : Option Int :=
  if c.year != 2025 && c.year != 2026 then none else
  let adults := (c.raw.getObjValD "adults").getArr?.toOption.getD #[]
  match ((adults[i]?.getD Json.null).getObjValD "iePrsiBusinessCapitalAllowances").getInt?.toOption with
  | some amount => if amount ≥ 0 then some (toCents amount) else none
  | none => none

/-- Ordinary business qualification is conditional on unrepresented exceptions.
The threshold includes earnings and adds back actual business capital allowances. -/
def classSBusinessUnsupported (c : Canon) : List String :=
  if c.year != 2025 && c.year != 2026 then [] else
  if c.adults.any (fun a => a.selfEmployment > 0) then
    ["Class S business qualification (SWCA20/21, Schedule1 Part3 paras3/4; SI312/1996 art.92): ordinary wages count toward the EUR5,000 threshold, but only represented reckonable income is charged. Actual business capital allowances already deducted from profits can be supplied per adult; absent/invalid amounts are unknown, so a below-threshold result may change. Ordinary insurance, residence and absence of prescribed-relative, pre-retirement or special-employment exceptions are conditional. Post-pensionable-age Class S requires separate actual birth-year and State-pension-award facts; without valid facts the age66 stop remains conditional. WFP excludes Class S contributions from its statutory deductions; allocation of income tax to Schedule E and claim-period income remain conditional. Zero/loss business with deductions and PAYE-director timing require further facts."] else []

def aggregateCapitalGainsUnsupported (c : Canon) : List String :=
  if c.year == 2026 && c.capitalGains > 0 then
    ["2026 aggregate capital-gains rate: Revenue's current guidance differs from the inherited rate for some disposal types; the later amending statutory provision is not verified. The inherited calculation is retained conditionally. Actual disposal date, type and relief facts are needed."] else []

/-- Actual birth year, only for the researched rule years. -/
def prsiBirthYear (c : Canon) (i : Nat) : Option Nat :=
  if c.year != 2025 && c.year != 2026 then none else
  let adults := (c.raw.getObjValD "adults").getArr?.toOption.getD #[]
  match ((adults[i]?.getD Json.null).getObjValD "iePrsiBirthYear").getInt?.toOption with
  | some birth => if birth > 0 && birth ≤ (c.year : Int) then some birth.toNat else none
  | none => none

/-- Explicit false asserts no contributory State-pension award before or during
the full represented year. Unknown and mid-year transitions are not reconstructed. -/
def statePensionContributoryAwarded (c : Canon) (i : Nat) : Option Bool :=
  if c.year != 2025 && c.year != 2026 then none else
  let adults := (c.raw.getObjValD "adults").getArr?.toOption.getD #[]
  ((adults[i]?.getD Json.null).getObjValAs? Bool "ieStatePensionContributoryAwarded").toOption

def continuingPrsiUnsupported (c : Canon) : List String :=
  if c.year != 2025 && c.year != 2026 then [] else
  if c.adults.any (fun a => a.age ≥ 66 && (a.wages > 0 || a.selfEmployment > 0 ||
      c.interest > 0 || c.dividends > 0 || c.rentalIncome > 0)) then
    ["Post-pensionable-age PRSI (SWCA12/20, SWMPA2023 ss.30/32): actual iePrsiBirthYear and explicit ieStatePensionContributoryAwarded=false establish birth on/after1January1958 and no award before or during the represented year; integer age must agree with birth year. Ordinary Class A and positive Case I/II Class S continue under70. Insurance/employment exceptions and full-year status are declared, not independently established. Missing, inconsistent or awarded facts retain a conditional age66 stop. Pure unearned-income classification, PAYE-director timing and mid-year awards require further inputs."] else []

/-- A declared non-Class-A employment is outside this selected component
comparison. Historical statutory Class J eligibility is not established. -/
def euromodPrsiClassJ (c : Canon) (i : Nat) (args : List String) : Bool :=
  if !(args.contains "--euromod-prsi") || c.year < 2022 || c.year > 2025 then false else
  let adults := (c.raw.getObjValD "adults").getArr?.toOption.getD #[]
  ((adults[i]?.getD Json.null).getObjValAs? Bool "iePrsiClassJ").toOption.getD false

def mkHH (c : Canon) (args : List String := []) : HH :=
  let n := c.adults.length
  -- extra field "ieShare1": percent of interest, dividends, rent and gains held by adult 1 (default: equal halves)
  let sh (x : Int) (i : Nat) : Int :=
    if n == 2 then
      match c.int? "ieShare1" with
      | some k => let a := x * (max 0 (min 100 k)) / 100; if i == 0 then a else x - a
      | none => if i == 0 then half1 x else half2 x
    else x
  let dir := (c.bool? "ieDirector").getD false
  let base := c.adults.zipIdx.map fun (a, i) =>
    ({ age := a.age, wages := toCents a.wages, pension := toCents a.pension, se := toCents a.selfEmployment,
       dividends := toCents (sh c.dividends i), rent := toCents (sh c.rentalIncome i),
       interest := toCents (sh c.interest i), gains := toCents (sh c.capitalGains i),
       director := dir && i == 0, prsiClassJ := prsiClassJEmployment c i || euromodPrsiClassJ c i args,
       oneParentPayment := toCents (oneParentFamilyPayment c i),
       prsiRuleYear := c.year, prsiBusinessCapitalAllowances := businessCapitalAllowances c i,
       prsiBirthYear := prsiBirthYear c i,
       statePensionContributoryAwarded := statePensionContributoryAwarded c i } : Person)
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

def itJson (r : ITResult) : Json := Json.mkObj [
  ("option", Json.str r.option), ("taxableIncome", toJson (euros r.taxable)), ("standardRateBand", toJson (euros r.band)),
  ("grossTaxCents", toJson r.grossTax), ("creditsCents", toJson r.credits), ("homeCarerCreditCents", toJson r.homeCarer),
  ("incomeTaxCents", toJson r.tax)]

/-- SWCA 2005 s. 227; S.I. 142/2007 art. 175, substituted by S.I. 447/2012 art. 6(b),
with S.I. 634/2019 art. 5: 38 paid employee hours per fortnight, employment expected to continue
at least three months; listed employment programmes are excluded. Minutes preserve fractional hours. -/
def wfpEmploymentEligible (c : Canon) : Bool :=
  let adults := match c.raw.getObjVal? "adults" with
    | .ok v => v.getArr?.toOption.getD #[]
    | .error _ => #[]
  let count (a : Json) (k : String) : Nat := (a.getObjValD k).getNat?.toOption.getD 0
  let excluded : List String := ["workPlacement", "communityEmployment", "ruralSocial", "youthEmploymentSupport", "tus"]
  let minutes := adults.toList.zipIdx.foldl (fun n (a, i) =>
    let wage := (c.adults[i]?.getD default).wages
    let programme := (a.getObjValD "employmentProgramme").getStr?.toOption.getD "none"
    if wage > 0 && count a "employmentExpectedMonths" >= 3 && !excluded.contains programme then
      n + count a "employmentMinutesPerFortnight"
    else n) 0
  minutes >= 2280

def euromodPrsiUnsupported (args : List String) (c : Canon) : List String :=
  if !(args.contains "--euromod-prsi") then [] else
  if c.year < 2022 || c.year > 2025 then
    [s!"EUROMOD PRSI comparison: published system for {c.year} unread; ordinary PRSI and other selected readings retained."]
  else
    ["EUROMOD PRSI comparison: published JRC J2.0+ employee Class A component for twelve ordinary employment months, fixed365/7 weeks, flat published rate and age16 through66 inclusive. This age rule does not establish statutory post66 insurance. Declared Class J/director exclusions remain conditional; the Class J statutory basis is not represented. Partial employment years, wage subsidies and public-sector insurance classes are outside this comparison. Other taxes, Class S and benefits retain their existing calculations; WFP net income uses the selected employee contribution."]

/-- Actual declaration of the published `IsInEducation` predicate. The optional
comparison scenario flag supplies missing older-child declarations only;
explicit false/invalid values are never overridden. No education is inferred. -/
def euromodChildEducation (c : Canon) (i : Nat) (args : List String) : Option Bool :=
  let children := (c.raw.getObjValD "children").getArr?.toOption.getD #[]
  let child := children[i]?.getD Json.null
  match child.getObjVal? "ieEuromodIsInEducation" with
  | .ok _ => (child.getObjValAs? Bool "ieEuromodIsInEducation").toOption
  | .error _ => if args.contains "--euromod-children-in-education" then some true else none

/-- Published JRC J2.0+ `bch_s` core component, separately from actual benefits.
IE_2022/2023: `140#m * (13/12)`; IE_2024: `140#m * (14/12)`;
IE_2025: `140#m * (54/52)`. `#m` is monthly, annualized by12.
Source dependent-child condition: under16, or IsInEducation and under18
in2022/23, under19 in2024/25. Separate2023 `bch_lump_s` is excluded.
Source family/award scope and immutable source hash: owner LAW_NOTES. -/
def euromodChildCore (c : Canon) (args : List String) : Option Int :=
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

def euromodChildCoreUnsupported (args : List String) (c : Canon) : List String :=
  if !(args.contains "--euromod-child-core") then [] else
  if c.year < 2022 || c.year > 2025 then
    [s!"EUROMOD child core comparison: published system for {c.year} unread; no comparison component emitted; actual benefits unchanged."]
  else
    ["EUROMOD child core comparison: euromodChildCoreCents is the published JRC J2.0+ bch_s component only, excluding separate bch_lump_s. It does not replace statutory childBenefitCents or benefits. The child list declares dependants in the represented one/two-adult family; parent links, residence, multiple births and partial-year awards are outside this comparison. Children16 or older require actual ieEuromodIsInEducation or the explicit --euromod-children-in-education scenario declaration; explicit false/invalid declarations are never overridden. Published age limits are under18 in2022/23, under19 in2024/25. The comparison covers at most99 qualifying children. The scenario flag applies only where the older-child predicate is needed; no education is inferred from age."] ++
    (if (euromodChildCore c args).isNone then
      ["EUROMOD child core comparison: older-child education unknown/invalid or family outside represented scope; no comparison component emitted."] else [])

def outOf (args : List String) (c : Canon) : Out :=
  let h := mkHH c args
  let childCore := if args.contains "--euromod-child-core" then euromodChildCore c args else none
  let el : Election := if args.contains "--joint" then .jointOnly else if args.contains "--single" then .singleOnly
    else .best
  let rd : Reading := { prsiFlat41 := args.contains "--oecd" || args.contains "--prsi41",
                        wfpExact := args.contains "--oecd" || args.contains "--wfp-exact",
                        wfpNoMinimum := args.contains "--wfp-nomin",
                        prsiFirstRate := args.contains "--prsi-first-rate",
                        euromodPrsi := args.contains "--euromod-prsi" }
  let y := ypFor c.year
  let r0 := hhCalc h el rd y
  let r := if c.year < 2025 || wfpEmploymentEligible c then r0 else
    { r0 with wfpWeekly := 0, wfp := 0 }
  let uns := (if c.charitable > 0 then ["charitable: no donor relief (TCA s. 848A relief goes to the charity)"] else [])
    ++ ["medical card (USC s. 531AN(3)) and rent tax credit (s. 473B) not in the household contract",
        "PRSI on unearned income read as Class S with the EUR 650 minimum (SWCA s. 20-21)",
        (if c.year < 2025 then "WFP: 38 hours a fortnight assumed when there are earnings; assessed on this year's income (in law: at claim, fixed 52 weeks)" else "WFP: employmentMinutesPerFortnight (at least 2280 combined) and employmentExpectedMonths (at least 3) are required; listed employmentProgramme values excluded. Missing eligibility inputs give no WFP. Income is assessed for this year (in law: at claim, fixed 52 weeks)."),
        "DIRT refund to over-65s (s. 267) not modelled"]
    ++ (if c.year == 2023 || c.year == 2024 then
      ["Ordinary child benefit assumes continuous entitlement for each included child throughout the year. The 2023 June EUR100 and December double payment, and the 2024 November/December double payments, are included. Partial-year eligibility, multiple-birth rates and the separate s.221B payment are not represented; the 2022 extra payment remains unread."] else [])
    -- Y2026
    ++ (if c.year = 2026 then ["2026: ordinary self-assessment Class S uses SWCA s.38BA annual month weighting. PAYE-director and mixed-base contributions retain the 2025 calculation pending timing inputs; age, birth-date and State-pension exceptions require further facts."] else [])
    ++ (if c.year < 2022 || (c.year > 2025 && c.year != 2026) then [s!"tax year {c.year} not modelled: computed with the {y.year} parameters"] else [])
  Out.make c "IE" "EUR" (euros r.it) (surtaxes := [("USC", euros r.usc), ("capitalGainsTax", euros r.cgt)])
    (employeeSocial := euros (r.prsiA + r.prsiS)) (benefits := euros (r.cb + r.wfp + r.oneParentPayment))
    (detail := [Out.dStr "taxYear" (toString y.year), Out.dStr "assessment" r.assessment,
      Out.d "taxableIncome" (euros (sumL (r.itParts.map (·.taxable)))),
      Out.d "taxBeforeCredits" (euros (sumL (r.itParts.map (·.grossTax)))),
      Out.d "incomeTaxCents" r.it, Out.d "dirtCents" r.dirt, Out.d "uscCents" r.usc,
      ("uscEachCents", toJson r.uscEach),
      Out.d "prsiClassA1Cents" r.prsiA, Out.d "prsiClassSCents" r.prsiS, Out.d "cgtCents" r.cgt,
      Out.d "childBenefitCents" r.cb, Out.d "wfpWeeklyCents" r.wfpWeekly, Out.d "wfpCents" r.wfp,
      Out.d "familyIncomeWeeklyCents" r.familyIncomeWeekly,
      Out.d "jointAssessmentTaxCents" r.jointTax, Out.d "singleAssessmentTaxCents" r.singleTax,
      ("returns", Json.arr (r.itParts.map itJson).toArray)] ++
      (if r.oneParentPayment > 0 then [Out.d "oneParentFamilyPaymentCents" r.oneParentPayment] else []) ++
       (match childCore with | some amount => [Out.d "euromodChildCoreCents" amount] | none => []))
    (unsupported := uns ++ euromodChildCoreUnsupported args c ++ euromodPrsiUnsupported args c ++ classJUnsupported c ++ continuingPrsiUnsupported c ++ classSBusinessUnsupported c ++ aggregateCapitalGainsUnsupported c ++ homeCarerUnsupported c r ++ (if r.oneParentPayment > 0 then
      ["One-Parent Family Payment is the declared actual annual taxable payment, included in benefits and income tax, excluded from USC/PRSI. Award eligibility and rate are not computed. WFP retains its annual-income convention; claim-date and fixed-award changes require further inputs."] else []))

def country : Country :=
  { code := "IE", name := "Ireland", currency := "EUR", year := "2022-2025", compute := outOf [],
    computeWith := outOf }

end IeTax26
