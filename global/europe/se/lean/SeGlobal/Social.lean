import SeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# SE 2025: employer social contributions (2200) and payroll taxes (3000)

Source: riksdagen.se (official) as captured by the Internet Archive: socialavgiftslagen 2025-07-10 (`se/law/sal_wb2025b.html`), lag om allmän löneavgift 2024-12-11 (`se/law/alf_wb20241211.html`; the live text, `alf_riksdagen`, shows 12,62 procent from Lag 2025:1360, for 2026).
* 2 kap. 26 §: "Arbetsgivaravgifterna är 19,80 procent av avgiftsunderlaget och utgörs av 1. sjukförsäkringsavgift 3,55 % 2. föräldraförsäkringsavgift 2,60 % 3. ålderspensionsavgift 10,21 % 4. efterlevandepensionsavgift 0,60 % 5. arbetsmarknadsavgift 2,64 % 6. arbetsskadeavgift 0,20 % Lag (2018:2085)"
* Lag om allmän löneavgift 3 §: "Allmän löneavgift tas ut med 11,62 procent av underlaget och tillfaller staten. Lag (2023:749)"
-/

namespace SeGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Arbetsgivaravgifter", sched := Schedule.flat 1980, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := { name := "Allmän löneavgift", sched := Schedule.flat 1162, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Socialavgiftslagen (2000:980) 2 kap. 26 §: 19,80 procent (Lag 2018:2085)"),
   (c1, .payroll, "Lag (1994:1920) om allmän löneavgift 3 §: 11,62 procent (Lag 2023:749)")]

/-- SFB 6 kap. 4 § and SAL 1 kap. 8 §: the flag declares a posting by the same employer,
whose business is in Sweden, expected to last at most one year, without overriding coverage rules. -/
def postedWork (a : Lean.Json) : Bool :=
  (a.getObjValAs? Bool "sePostingBySwedishEmployerExpectedMaxOneYear").toOption.getD false

/-- IL 3 kap. 9–12 §§: this separate declaration covers the full foreign remuneration. -/
def exemptForeignWork (a : Lean.Json) : Bool :=
  (a.getObjValAs? Bool "seForeignWorkExemptionEligible").toOption.getD false

/-- SAL 1 kap. 8 §, 2 kap. 4 and 12 §§: an explicit eligible flag covers other cases; a
qualifying posting also supplies coverage. Exempt remuneration is excluded. `wagesForWorkAbroad`
is separate from `wages`; remaining eligibility conditions must be declared or are unread. -/
def householdSscWage (g : CanonGlobal) (i : Nat) (w : Int) : Int :=
  match (TaxKernel.K.«adults».arr g.household.raw)[i]? with
  | none => w
  | some a =>
    -- SAL 2 kap. 10 a/10 c §§: annual table or decision value is separately declared.
    let added := (a.getObjValAs? Int "__seHousingMarketAdded").toOption.getD 0
    let housing := (a.getObjValAs? Int "seEmployerHousingContributionValue").toOption.getD added
    let w' := if added > 0 then max 0 (w - added + max 0 housing) else w
    let eligibility := (a.getObjValAs? Bool "seForeignWorkSscEligible").toOption
    if !exemptForeignWork a && eligibility.getD (postedWork a) then
      w' + max 0 ((a.getObjValAs? Int "wagesForWorkAbroad").toOption.getD 0)
    else w'

/-- SAL 2 kap. 10 a/10 c §§ and SFB 59 kap. 35 §: employer and pension values need separate facts. -/
def housingSscNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  let adults := (TaxKernel.K.«adults».arr g.household.raw).toList
  let incomplete := adults.any fun a =>
    let h := (a.getObjValAs? Int "employerHousingValue").toOption
    let e := (a.getObjValAs? Int "seEmployerHousingContributionValue").toOption
    match h, e with
    | some hv, some ev => decide (hv < 0 ∨ ev < 0 ∨ (hv ≤ 0 ∧ ev > 0))
    | some hv, none => decide (hv ≠ 0)
    | none, some ev => decide (ev ≠ 0)
    | none, none => false
  let housing := adults.any fun a => decide (((a.getObjValAs? Int "employerHousingValue").toOption.getD 0) > 0)
  (if incomplete then [
    "2200: employer housing table or decision value is missing or invalid; the contribution is provisional (grade C).",
    "3000: employer housing table or decision value is missing or invalid; the payroll tax is provisional (grade C)."] else []) ++
  (if housing then [
    "2100: pensionable housing benefit valuation has not been independently established; the contribution is provisional (grade C).",
    "1100: the related employee pension-fee credit may be incomplete; the tax result is provisional (grade C)."] else [])

def foreignSscNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  let adults := (TaxKernel.K.«adults».arr g.household.raw).toList
  let hasWage := fun a => decide (0 < (a.getObjValAs? Int "wagesForWorkAbroad").toOption.getD 0)
  let missing := adults.any fun a => hasWage a &&
    (a.getObjValAs? Bool "seForeignWorkSscEligible").toOption.isNone && !exemptForeignWork a
  let absentCoverage := adults.any fun a => hasWage a &&
    (a.getObjValAs? Bool "seForeignWorkSscEligible").toOption.isNone && !postedWork a && !exemptForeignWork a
  let postedPending := adults.any fun a => hasWage a &&
    (a.getObjValAs? Bool "seForeignWorkSscEligible").toOption.isNone && postedWork a && !exemptForeignWork a
  let conflict := adults.any fun a => hasWage a && exemptForeignWork a &&
    ((a.getObjValAs? Bool "seForeignWorkSscEligible").toOption == some true)
  (if missing && absentCoverage then ["Foreign-work employer contributions: Swedish coverage and contribution eligibility are not stated; foreign remuneration is unread (grade C)."] else []) ++
  (if postedPending then ["Foreign-work employer contributions: posting coverage is declared; taxable status and other contribution conditions remain unconfirmed (grade C)."] else []) ++
  (if conflict then ["Foreign-work employer contributions: eligibility conflicts with the declared income-tax exemption; tax-free remuneration is excluded (SAL 2 kap. 12 §)."] else []) ++
  -- SAL 1 kap. 8 § and 2 kap. 4/12 §§: the computed domestic subtotal is not a complete assessment.
  (if missing || conflict then [
    "2200 employer contributions: foreign-work eligibility is incomplete or conflicting; the reported amount is provisional (grade C).",
    "3000 payroll tax: foreign-work eligibility is incomplete or conflicting; the reported amount is provisional (grade C)."] else [])

/-- Socialavgiftslagen2000:980,2kap14/26/27 andtransition2000:980point5;
Lag1994:1920,1/3ss. Held parliamentary text dated2025-07-10,2024-12-11.
https://www.riksdagen.se/sv/dokument-och-lagar/dokument/svensk-forfattningssamling/socialavgiftslag-2000980_sfs-2000-980/
https://www.riksdagen.se/sv/dokument-och-lagar/dokument/svensk-forfattningssamling/lag-19941920-om-allman-loneavgift_sfs-1994-1920/
2025: born1938..1958 only10.21% pension; born1937orbefore noemployercontributions.
Below1000annualpayment perrecipient is exempt. sePrivatePayerEligible declares
all2kap6/7conditions for private nonbusiness payments below10000 (no guardian
exception or agreement to pay employercontributions). Company input is uniform.
Adultage means ageattained during2025; seEmployerBirthYear explicitly overrides
allhouseholdadults, sePayrollBirthYear describes allcompanyworkers(default1985). -/
def applicable2025 (g : CanonGlobal) (w birthYear : Int) : List (Contribution × Oecd × String) :=
  if g.year != 2025 then contribs else
  let privateExempt := g.entity != .company &&
    (g.raw.getObjValAs? Bool "sePrivatePayerEligible").toOption.getD false && w < 10000
  if w < 1000 || privateExempt || birthYear <= 1937 then [] else
  if birthYear <= 1958 then
    [({ c0 with sched := Schedule.flat 1021 }, .sscEmployer,
      "Socialavgiftslagen2kap26/27 (Lag2022:888),transition2000:980point5; Lag1994:1920s1:2025born1938..1958pension10.21%,nopayrolllevy")]
  else contribs

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    let w := householdSscWage g i a.wages
    if w ≤ 0 then [] else
    -- Socialavgiftslagen (2000:980) 2 kap. 4 § 2 and 27 §: declared eligible remuneration and birth year.
    let householdYear := (g.household.int? "seEmployerBirthYear").getD 0
    let globalYear := (g.raw.getObjValAs? Int "seEmployerBirthYear").toOption.getD 0
    let birthYear := if householdYear > 0 then householdYear else if globalYear > 0 then globalYear else 2025 - (a.age : Int)
    (applicable2025 g w birthYear).map fun (c, o, st) =>
      charge o c.name w id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  let declaredYear := (g.raw.getObjValAs? Int "sePayrollBirthYear").toOption.getD 0
  let birthYear := if declaredYear > 0 then declaredYear else 1985
  (applicable2025 g avg birthYear).map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.payroll, .sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["SE 2200/3000: riksdagen.se via Internet Archive 2024-12-11 / 2025-07-10"]

set_option linter.unusedVariables false in
def unsupportedCore (args : List String) (g : CanonGlobal) : List String :=
  if g.year == 2025 then
    ["2025 employer profile: adultage is ageattained duringyear, with optional seEmployerBirthYear overriding alladults; companysePayrollBirthYear(default1985) andequalannualpay apply to allworkers. Annual1000payment threshold is perrecipient from onepayer; sePrivatePayerEligible declares all2kap6/7conditions for nonbusiness privatepayments. Other reliefs, specialpaymenttypes, socialinsuranceagreements andmixedworkforce profiles are not represented."]
  else
  (if g.household.adults.any (fun a => 0 < a.wages) then ["persons over 66/67 (only ålderspensionsavgift, 2 kap. 27 §) and the young-person reductions not modelled; adults' ages not used"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  housingSscNotes g ++ foreignSscNotes g ++ unsupportedCore args g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 9900
#guard c0.amount 200000 == 39600
#guard c1.amount 50000 == 5810
#guard c1.amount 200000 == 23240

end SeGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/alf_wb20241211.txt: "cket gäller inte den som bara ska betala ålderspensionsavgift enligt 3 kap. 15 eller 16 § socialavgiftslagen. Lag (2024:543) . 3 § Allmän löneavgift tas ut med 11,62 procent av underlaget och tillfall", quoted; allmän löneavgift 11,62 %): earnings 10,000 and 50,000, below any ceiling, bear 1,162 and 5,810
#guard SeGlobal.Social.c1.amount 10000 == 1162
#guard SeGlobal.Social.c1.amount 50000 == 5810
-- B3 social statute tests: end
