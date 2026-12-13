import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Nepal: income tax of a resident natural person, income year 2081/82 (16 July 2024 - 16 July 2025)

Access tier A. CONTRACTWORLD: the fiscal year that holds most of calendar 2025 is 2081/82 (1 Jan - 16 Jul 2025,
196 days) rather than 2082/83 (17 Jul - 31 Dec 2025, 168 days). Both give the same model: the income-tax Act provisions used here were last changed by the Finance Act 2080 or earlier (the footnotes of the consolidated Act text date each wording).

Statute: आयकर ऐन, २०५८ (Income Tax Act 2058) "आर्थिक ऐन, २०८२ ले गरेको संशोधन सहित" (consolidated with the
amendments up to the Finance Act 2082), published by the Government of Nepal on its document CDN
(giwmscdnone.gov.np/media/pdf_upload/...; the CDN refuses scripted GETs, so read from the Internet Archive copy of
2026-04-20, `np/law/ita2058_fa2082.pdf`, sha256 8a1ca760...; text layer in Devanagari, checked against the page
text). Schedule 1 para 1 (1), (2), (9क), (11); s. 12; s. 50; s. 63; s. 88 (2)(क), (3); s. 92 (1)(क), (ङ).
Income Tax Rules 2059 r. 21: official IRD 15th amendment (2081/02/15) for the 2025 key, held as
`np/law/ird_income_tax_rules2059_15th_amendment_2081.pdf`; official IRD 16th amendment (2082/02/15) for the 2026
key, held as `np/law/ird_income_tax_rules2059_16th_amendment.pdf`. Global law holds only the 2018 Law Commission
compilation (outdated).
The Finance Act 2081 itself is on mof.gov.np as a flip-book whose PDF the CDN does not serve to scripts.
-/

namespace NpTax
open TaxKernel

def roundR : Rule := { mode := .halfUp }

/-- Schedule 1 para 1 (1) (natural person; (ङ) as amended by the Finance Act 2080): (क) up to 5 lakh of employment
taxable income 1 %; (ख) 5-7 lakh: 5,000 + 10 %; (ग) 7-10 lakh: 25,000 + 20 %; (घ) 10-20 lakh: 85,000 + 30 %; (ङ) 20-50
lakh: "खण्ड (घ) बमोजिम लागेको करको दरमा थप बीस प्रतिशत" (30 % + 20 % of 30 % = 36 %), above 50 lakh "थप तीस प्रतिशत"
(30 % + 30 % of 30 % = 39 %). The 1 % of (क) is shown separately (`sst`); the band schedule has 0 there. -/
def single : Schedule :=
  Schedule.ofList [(0, 0), (500000, 1000), (700000, 2000), (1000000, 3000), (2000000, 3600), (5000000, 3900)]

-- provenance: property (well-formedness of the parameter record)
theorem single_valid : TaxKernel.Schedule.wf single = true := by decide

/-- Para 1 (2): a couple that elects under s. 50: (क) 6 lakh 1 %; (ख) 6-8 lakh 6,000 + 10 %; (ग) 8-11 lakh 26,000 +
20 %; (घ) 11-20 lakh 86,000 + 30 %; (ङ) as (1). -/
def couple : Schedule :=
  Schedule.ofList [(0, 0), (600000, 1000), (800000, 2000), (1100000, 3000), (2000000, 3600), (5000000, 3900)]

-- provenance: property (well-formedness of the parameter record)
theorem couple_valid : TaxKernel.Schedule.wf couple = true := by decide

def firstBand (isCouple : Bool) : Int := if isCouple then 600000 else 500000

/- The printed amounts (5,000 / 25,000 / 85,000; couple 6,000 / 26,000 / 86,000) are the 1 % band plus the band sums. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (single.ticks 700000) / BP + 5000 = 25000 ∧ (single.ticks 1000000) / BP + 5000 = 85000
#guard (couple.ticks 800000) / BP + 6000 = 26000 ∧ (couple.ticks 1100000) / BP + 6000 = 86000

/-- Para 1 (1)(क) proviso: the 1 % does not apply to registered sole proprietors, pension income, or a person who
contributes to the contribution-based Social Security Fund or a pension fund. -/
def sst (empTI band : Int) (exempt : Bool) : Int := if exempt then 0 else divR .halfUp (100 * min (pos empTI) band) BP

/-- Income Tax Act, Schedule 1 para. 1 (9क): a resident natural person with pension income deducts 25% of the
first-band amount: “पाँच लाख रुपैयाँसम्म रोजगारीको करयोग्य आय भएमा एक प्रतिशत” for an individual and
“छ लाख रुपैयाँसम्म रोजगारीको करयोग्य आय भएमा एक प्रतिशत” for a §50 couple. The para. 1 (9क) text says
“उल्लिखित रकमको पच्चीस प्रतिशत रकम करयोग्य आयबाट घटाई”. Income Tax Rules 2059 r. 39 caps the deduction at
pension income: “ऐनको अनुसूची-१ को दफा १ को उपदफा (9क) बमोजिम कट्टी गरिने रकम निवृत्तिभरण आयभन्दा बढी हुने छैन।”
The same rule is in the 15th amendment (FY2081/82) and 16th amendment (FY2082/83). -/
def pensionDeduction (isCouple : Bool) (pension : Int) : Int := if pension > 0 then min pension (firstBand isCouple / 4) else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pensionDeduction false 100000 = 100000 ∧ pensionDeduction false 200000 = 125000
#guard pensionDeduction true 100000 = 100000 ∧ pensionDeduction true 200000 = 150000

/-- Income Tax Rules 2059 r. 21 (15th amendment 2081/02/15 for FY2081/82; 16th amendment 2082/02/15 for
FY2082/83): an approved-fund beneficiary may deduct a contribution up to "पाँच लाख रुपैयाँ वा निजको निर्धारणयोग्य
आयको एकतिहाइमा जुन घटी हुन्छ". This is the s. 63 contribution cap; it does not change the separate pension-income
relief in Schedule 1 para. 1 (9क). -/
def retirementCap (assessable : Int) : Int := min 500000 (pos assessable / 3)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard retirementCap 900000 = 300000 ∧ retirementCap 1500000 = 500000 ∧ retirementCap 3000000 = 500000

/-- s. 12 (2): donations deductible up to "एक लाख रुपैयाँ वा ... समायोजित करयोग्य आयको पाँच प्रतिशत" whichever is less. -/
def donationCap (adjusted : Int) : Int := min 100000 (divR .down (500 * pos adjusted) BP)

/-- s. 88 (2)(क) 5 % on dividends and s. 88 (3) 6 % on bank and listed-company interest to natural persons; both
final withholding payments under s. 92 (1)(क) and (ङ). -/
def dividendRate : Int := 500
def interestRate : Int := 600

/-- Tax of one return (one person, or an electing couple): employment income, other business income, pension. -/
structure ReturnIn where
  isCouple : Bool
  emp : Int
  bus : Int
  pension : Int
  retirement : Int
  donation : Int
  ssf : Bool
  womanOnlyRemuneration : Bool

structure ReturnOut where
  ti : Int
  tax : Int
  sstAmt : Int

/-- Head-loss ring-fencing, FY 2081/82 (year key 2025) and FY 2082/83 (year key 2026):
Income Tax Act 2058 (consolidated through Finance Act 2082, IRD official PDF
https://ird.gov.np/content/13405/income-tax-act--2058--as-amended-by/, held copy
ird_ita2058_fa2082.pdf SHA256 8a1ca760b1a0bd02de293edeb31c2ab111c9c1f151841e27164cf55081d4a7b0),
s. 5 & s. 6 (p. 19: separate heads "(क) व्यवसाय, (ख) रोजगारी, (ग) लगानी, र (घ) आकस्मिक लाभ") and
s. 20(1) (pp. 40–41: "२०. व्यवसाय वा लगानीबाट नोक्सानीः (१) कुनै व्यक्तिले कुनै आय वर्षमा कुनै व्यवसाय वा
लगानीबाट भएको आय गणना गर्ने प्रयोजनको लागि देहायका नोक्सानी कट्टी गर्न पाउनेछः (क) सो व्यक्तिले अन्य कुनै
व्यवसायबाट ब्यहोर्नु परेको सो वर्षको कुनै कट्टी हुन नपाएको नोक्सानी").
An unrelieved business loss is deductible only in computing income from a business or investment,
never against employment income (s. 8, "रोजगारीको आय"). Non-negative head floors (`pos`) apply to each
head (`emp`, `bus`, `pension`); for a couple electing under s. 50, `r.bus` is combined business net
before `pos`, allowing intra-head business offset while preventing deduction against employment. -/
def taxReturn (r : ReturnIn) : ReturnOut :=
  let emp := pos r.emp
  let bus := pos r.bus
  let pen := pos r.pension
  let assess := emp + bus + pen
  let ret := min r.retirement (retirementCap assess)
  let adj := pos (assess - ret)
  let don := min r.donation (donationCap adj)
  let pd := pensionDeduction r.isCouple pen
  let ti := pos (adj - don - pd)
  let empTI := min ti (pos (emp - ret))
  let s := if r.isCouple then couple else single
  let main := s.tax roundR ti
  let soc := sst empTI (firstBand r.isCouple) (r.ssf || (emp = 0 && pen > 0))
  -- Para 1 (11): a resident woman earning only remuneration gets a 10 % rebate of the tax (applied to both parts).
  let reb (x : Int) : Int := if r.womanOnlyRemuneration && r.bus = 0 then x - divR .halfUp (x * 1000) BP else x
  { ti, tax := reb main + reb soc, sstAmt := reb soc }

/-- Formal-sector SSF, 2025 and 2026: Social Security Scheme Operation Procedure 2075,
section 25 (fourth amendment, carried in the fifth-amendment consolidation approved 2081/09/10,
effective 2082 Baisakh 1). Official SSF PDF, fetched 2026-11-26:
https://ssf.gov.np/images/news/17406520344566_Social%20Security%20Operation%20Procedure%202075%20with%205th%20ammendment.pdf
SHA256 861063f57916d1c614d78cc83374e74546610d641caa40a533a71cef2511fda1, page 17:
"रोजगारदाताले श्रमिकको आधारभूत पारिश्रमिकबाट ११ प्रतिशत रकम कट्टी गरी
सो रकममा श्रमिकको आधारभूत पारिश्रमिकको २० प्रतिशत रकम थप गरी कुल ३१ प्रतिशत रकम
कोषमा जम्मा गर्नेछन्". The employee rate is 11 percent of basic remuneration, never
an inferred share of gross remuneration. npSSF declares participation; npBasicSalary1/2
give each earner's annual basic remuneration. Otherwise npBasicShare states the
basic-remuneration share of wages as an exact decimal, bounded between zero and one.
Without either field, stated wages of an SSF member denote wholly basic remuneration.
These input facts do not change the statutory contribution base.
The current wording is verified for 2026; pre-amendment 2025 wording remains unread.
The existing employee rate is retained for both keys; only missing-base handling changes.
Section 19(1) allocates employee 10% and employer 18.33% to the retirement fund.
ITA s. 8(2)(च) includes employer retirement contributions in employment income;
ITA s. 63(2)-(3) / Rule 21 limit the combined contribution deduction.
pensionContributions remains additional approved retirement contributions.

Contribution-based Social Security Act 2074 (योगदानमा आधारित सामाजिक सुरक्षा ऐन, २०७४,
official SSF PDF https://ssf.gov.np/list/act_regulation/contribution-based-social-security-act-2074,
SHA256 73bc8c4461cd94de6539b858cb81dd52b98a3b28c8aca8502c31cc2e9308bda8) ss. 4(1), 7(1), 19(1), 20(1), 9(4)
mandate enlistment and contributions of formal employers and workers.
For FY 2082/83 (tax year key 2026, `defaultSsf = true`), wage earners default to SSF participation unless
`npSSF = false` is stated. For FY 2081/82 (tax year key 2025, `defaultSsf = false`), prior behavior is preserved. -/
def ssfEnabled (defaultSsf : Bool) (c : HouseholdLine) : Bool :=
  (c.bool? "npSSF").getD (defaultSsf && c.adults.any (·.wages > 0))

def ssfContributionWith (defaultSsf : Bool) (rateBp : Int) (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  if ssfEnabled defaultSsf c && a.wages > 0 then
    match c.int? (if i = 0 then "npBasicSalary1" else "npBasicSalary2") with
    | some basic => divR .down (rateBp * min (pos basic) (pos a.wages)) BP
    | none =>
      match c.raw.getObjVal? TaxKernel.K.«npBasicShare».name with
      | .ok (.num share) =>
        let den : Int := (10 : Int) ^ share.exponent
        let num := min den (pos share.mantissa)
        -- Procedure 2075 ss.19,25: "आधारभूत पारिश्रमिक"; share states basic remuneration.
        divR .down (rateBp * pos a.wages * num) (BP * den)
      | _ => divR .down (rateBp * pos a.wages) BP -- Procedure 2075 s.25: stated wages denote basic pay.
  else 0

def ssfContribution (rateBp : Int) (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  ssfContributionWith false rateBp c i a

-- Procedure 2075 s.25: "आधारभूत पारिश्रमिकबाट ११ प्रतिशत" (total employee SSF).
def ssfEmployee (c : HouseholdLine) (i : Nat) (a : Adult) : Int := ssfContribution 1100 c i a
-- Procedure 2075 s.19(1): "श्रमिकले सञ्चयकोष वापत गर्ने १० प्रतिशत योगदान".
def ssfEmployeeRetirement (c : HouseholdLine) (i : Nat) (a : Adult) : Int := ssfContribution 1000 c i a
-- Procedure 2075 s.19(1): "जम्मा १८.३३ प्रतिशत रकम" paid by the employer to retirement.
-- Unamended s.19(1) applies in FY2081/82 and FY2082/83; ITA s.8(2)(च) includes it in employment income.
def ssfEmployerRetirement (c : HouseholdLine) (i : Nat) (a : Adult) : Int := ssfContribution 1833 c i a

def computeWithSsfDefault (defaultSsf : Bool) (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let female (i : Nat) := c.str? (if i = 0 then "npSex1" else "npSex2") == some "female"
  let ssf := ssfEnabled defaultSsf c
  let empSsf (i : Nat) (a : Adult) := ssfContributionWith defaultSsf 1100 c i a
  let empRet (i : Nat) (a : Adult) := ssfContributionWith defaultSsf 1000 c i a
  let erRet (i : Nat) (a : Adult) := ssfContributionWith defaultSsf 1833 c i a
  -- Income Tax Act 2058 s. 2 (sa) proviso and s. 88 (1) (5) (kha): house rent received by a natural person "other than a
  -- sole proprietorship firm" is not rent under the Act (it is left to the local house-rent tax); received by the
  -- firm it is income of the year, set against the firm's result. A line with rentalIncome and a business result does
  -- not say which, so the household states it: `rentReceivedByFirm` true = the rent (taken net of its costs) is the
  -- first adult's firm's income; absent or false = private rent, as before.
  let firmRent : Int := if (c.bool? "rentReceivedByFirm").getD false then pos c.rentalIncome else 0
  let mk (i : Nat) (a : Adult) : ReturnIn :=
    { isCouple := false, emp := a.wages + erRet i a, -- ITA s.8(2)(च): employer retirement contributions.
      bus := a.selfEmployment + (if i = 0 then firmRent else 0), pension := a.pension,
      retirement := (if i = 0 then c.pensionContributions else 0) + empRet i a + erRet i a, -- ITA s.63(2)-(3), Rule 21: one capped deduction.
      donation := if i = 0 then c.charitable else 0,
      ssf := ssf, womanOnlyRemuneration := female i && a.selfEmployment = 0 && (i != 0 || firmRent = 0) }
  let sep := (c.adults.zip (List.range n)).map fun (a, i) => taxReturn (mk i a)
  let sepTax := sumInts (sep.map (·.tax))
  -- s. 50: a resident person and resident spouse may elect to be treated as a couple (one return).
  let coupleR : Option ReturnOut :=
    if n = 2 && c.married then
      let a := c.adult1
      let b := c.adults[1]!
      let r : ReturnIn :=
        { isCouple := true, emp := a.wages + b.wages + erRet 0 a + erRet 1 b, -- ITA s.8(2)(च).
          bus := a.selfEmployment + b.selfEmployment + firmRent, pension := a.pension + b.pension,
          retirement := c.pensionContributions + empRet 0 a + empRet 1 b + erRet 0 a + erRet 1 b, -- ITA s.63/Rule 21.
          donation := c.charitable,
          ssf := ssf, womanOnlyRemuneration := false }
      some (taxReturn r)
    else none
  let forced := c.bool? "npCoupleElection"
  let useCouple := match coupleR, forced with
    | some _, some f => f
    | some r, none => r.tax < sepTax
    | none, _ => false
  let (tax, ti, sstT) := match coupleR, useCouple with
    | some r, true => (r.tax, r.ti, r.sstAmt)
    | _, _ => (sepTax, sumInts (sep.map (·.ti)), sumInts (sep.map (·.sstAmt)))
  let ssfDesc :=
    if defaultSsf then
      "women's 10 % rebate (para 1 (11)) applied only with npSex1/npSex2 = female; Social Security Fund employee contributions (Act 2074 ss. 2(छ), 4(1), 7, 19(1), 20(1); Procedure 2075 ss. 19(1), 25): 11 % of basic remuneration (10 % employee + 18.33 % employer retirement allocation under ITA ss. 8(2)(च), 63), applied by default to wage earners unless npSSF is false; explicit npBasicSalary1/npBasicSalary2 takes precedence, otherwise npBasicShare specifies the basic fraction of wages, defaulting to one; pensionContributions is additional approved retirement contributions"
    else
      "women's 10 % rebate (para 1 (11)) applied only with npSex1/npSex2 = female; Social Security Fund employee contributions: section 25, 11 % of basic remuneration when npSSF is true; explicit npBasicSalary1/npBasicSalary2 takes precedence, otherwise npBasicShare specifies the basic fraction of wages, defaulting to one; pensionContributions is additional approved retirement contributions"
  Out.make c "NP" "NPR" (tax - sstT)
    (employeeSocial := sumInts ((c.adults.zipIdx).map fun (a, i) => empSsf i a))
    (surtaxes := [("socialSecurityTax1pct", sstT), ("interestFinal6", divR .halfUp (interestRate * pos c.interest) BP),
                  ("dividendFinal5", divR .halfUp (dividendRate * pos c.dividends) BP)])
    (detail := [Out.d "taxableIncome" ti, Out.dStr "unit" (if useCouple then "couple (s. 50 election)" else "individual")])
    (unsupported := (if c.rentalIncome ≠ 0 && firmRent = 0 then ["rental income of a non-business natural person: final payment (s. 92 (1)(ख)) taxed by local government house-rent tax; not modelled (rent received by a sole proprietorship firm: state rentReceivedByFirm)"] else []) ++
      (if c.capitalGains ≠ 0 then ["gains on non-business taxable assets (para 1 (4): 5 %/7.5 %/10 % by asset and holding) not modelled"] else []) ++
      [ssfDesc] ++
      -- Act 2074 s.2(छ) and Procedure 2075 s.25 retain basic remuneration as the base.
      -- Household convention applies only when neither basic salary nor a basic share is stated.
      (if ssf && (match c.raw.getObjVal? TaxKernel.K.«npBasicShare».name with | .ok (.num _) => false | _ => true) && (c.adults.zipIdx.any fun (a, i) =>
            a.wages > 0 && (c.int? (if i = 0 then "npBasicSalary1" else "npBasicSalary2")).isNone)
       then ["SSF input convention: without npBasicSalary1/npBasicSalary2, stated wages of an enrolled earner are treated as wholly basic remuneration"]
       else []))

def compute (c : HouseholdLine) : Out := computeWithSsfDefault false c

/-- FY 2082/83 (tax year key 2026): statutory mandatory SSF default for wage earners (Act 2074 ss. 4(1), 7, 19(1), 20(1);
Procedure 2075 ss. 19(1), 25; ITA 2058 ss. 8(2)(च), 63, Schedule 1 para 1(1)(क)/(2)(क) provisos). -/
def compute26 (c : HouseholdLine) : Out := computeWithSsfDefault true c

def country : Country :=
  { code := "NP", name := "Nepal (income year 2081/82)", currency := "NPR", year := "2081/82 (2024-25)", compute := compute }

def country26 : Country :=
  { code := "NP", name := "Nepal (income year 2082/83)", currency := "NPR", year := "2082/83 (2025-26)",
    compute := compute26, computeWith := fun _ c => compute26 c }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : single.progressive = true := by decide
abbrev sched : Schedule := single

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

-- ITA 2058 ss. 6, 20(1): business loss does not reduce employment assessable/taxable income.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let o := taxReturn { isCouple := false, emp := 7500000, bus := -5000000, pension := 0, retirement := 0, donation := 0, ssf := false, womanOnlyRemuneration := false }; (o.ti, o.tax, o.sstAmt) == (7500000, 2440000, 5000))
#guard (let o := taxReturn { isCouple := false, emp := 750000, bus := -500000, pension := 0, retirement := 0, donation := 0, ssf := false, womanOnlyRemuneration := false }; (o.ti, o.tax, o.sstAmt) == (750000, 35000, 5000))

-- FY 2082/83 (2026) SSF default vs opt-out and FY 2081/82 (2025) preservation guards (5,000,000 NPR wage).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let c : HouseholdLine := { id := "np26-ssf-default", adults := [{ wages := 5000000 }] }
        let o := country26.computeWith [] c
        (o.incomeTax, o.employeeSocial) == (1622435, 550000))
#guard (let c : HouseholdLine := { id := "np26-ssf-optout", adults := [{ wages := 5000000 }], raw := Lean.Json.mkObj [("npSSF", Lean.toJson false)] }
        let o := compute26 c
        (o.incomeTax, o.employeeSocial) == (1460000, 0))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let c : HouseholdLine := { id := "np25-ssf-preserved", adults := [{ wages := 5000000 }] }
        let o := compute c
        (o.incomeTax, o.employeeSocial) == (1460000, 0))

end NpTax
