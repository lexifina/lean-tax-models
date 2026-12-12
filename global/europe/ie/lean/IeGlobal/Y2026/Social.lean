import IeGlobal.Social

/-! # IE 2026: employer PRSI Class A (2200)

DSP PRSI advance notices (research ie.json entry 12, A; assets.gov.ie 20251008_Advance_Notice_2026_Final.pdf): the
weekly threshold of the lower employer rate rises from EUR 527 to EUR 552 from 1 January 2026; the Class A employer rates
9.00 % / 11.25 % rise to 9.15 % / 11.40 % from 1 October 2026 (PRSI Roadmap, SW(MP)A 2024 Table). The DSP rates include
the 1 % National Training Fund levy, which the 2025 family does not charge (its SWCA rates are 7.9 / 10.15 % and 8 /
10.25 % where DSP prints 8.9 / 11.15 % and 9.0 / 11.25 %): so the SWCA rates here are 8 % / 10.25 % to 30.9.2026 and
8.15 % / 10.40 % from 1.10.2026 (interpretation, builder 2). Year convention as the 2025 family: 52 equal weekly
payments, the first 39 at the January-September rate. -/

namespace IeGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def prsiThresholdYear : Int := 52 * 552

def prsiEmployerRaw (w : Int) : Int :=
  if w ≤ 0 then 0 else
  let low := decide (w ≤ prsiThresholdYear)
  let w1 := w * 39 / 52
  let w2 := w - w1
  w1 * (if low then 800 else 1025) + w2 * (if low then 815 else 1040)

def prsiEmployer (w : Int) : Int :=
  prsiEmployerRaw w / 10000

/-- SWCA 2005 s. 13(2)(d), SW(MP)A 2024 s. 3 Table items 2-3, DSP 2026 threshold EUR 552/week. -/
def prsiEmployerCompany (payroll n : Int) : Int :=
  if payroll ≤ 0 then 0 else
  let cnt := max 1 n
  let avg := payroll / cnt
  let rem := payroll % cnt
  ((cnt - rem) * prsiEmployerRaw avg + rem * prsiEmployerRaw (avg + 1)) / 10000

def statute : String :=
  "Social Welfare Consolidation Act 2005 s. 13 (2) (d) (i)-(ii) as amended for 2026 (DSP PRSI advance notice Oct 2025: threshold EUR 552 a week from 1.1.2026; rates +0,15 points from 1.10.2026): 8 % / 10.25 % to 30.9.2026, 8.15 % / 10.40 % from 1.10.2026 (DSP totals 9.00 / 11.25 and 9.15 / 11.40 % include the 1 % NTF levy, charged separately on explicitly declared liable employment), the whole week's pay at one rate"

def contribs : List (String × (Int → Int) × Oecd × String) :=
  [("Employer PRSI (Class A)", prsiEmployer, .sscEmployer, statute)]

def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    if IeGlobal.Social.isHouseholdClassJ g.year g.household i a.wages then
      [charge .sscEmployer "Employer PRSI (Class J)" a.wages id
        (fun w => IeGlobal.Social.prsiEmployerJ g.year w) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .employer) (statute := IeGlobal.Social.classJStatute)]
    else contribs.map fun (nm, f, o, st) =>
      charge o nm a.wages id (fun x => f x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (SWCA 2005 s. 13(2)(d), DSP 2026 threshold EUR 552/week;
SWCA 2005 Sch. 1 Pt. 2 para. 5 & S.I. No. 312/1996 arts. 88(1),(2)(a)(ii), 90 for < EUR 38/week Class J). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := IeGlobal.Social.companyEmployees g
  let avg := g.company.payroll / n
  let rem := g.company.payroll % n
  let thrJ := IeGlobal.Social.prsiClassJThresholdYear
  let allLow := (rem == 0 && avg < thrJ) || (rem > 0 && avg + 1 < thrJ)
  if IeGlobal.Social.companyClassJ g || allLow then
    [charge .sscEmployer "Employer PRSI (Class J)" g.company.payroll id
      (fun _ => IeGlobal.Social.prsiEmployerJCompany g.year g.company.payroll n) (event := "payroll")
      (level := .social) (statute := IeGlobal.Social.classJStatute)]
  else if avg < thrJ && rem > 0 then
    let lowPay := (n - rem) * avg
    let hiPay := rem * (avg + 1)
    [charge .sscEmployer "Employer PRSI (Class J)" lowPay id
      (fun _ => ((n - rem) * IeGlobal.Social.prsiEmployerJRaw g.year avg) / 10000) (event := "payroll")
      (level := .social) (statute := IeGlobal.Social.classJStatute),
     charge .sscEmployer "Employer PRSI (Class A)" hiPay id
      (fun _ => (rem * prsiEmployerRaw (avg + 1)) / 10000) (event := "payroll")
      (level := .social) (statute := statute)]
  else
    [charge .sscEmployer "Employer PRSI (Class A)" g.company.payroll id
      (fun _ => prsiEmployerCompany g.company.payroll n) (event := "payroll") (level := .social)
      (statute := statute)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer, .payroll],
     run := fun args g prev => householdCharges g ++ companyCharges g ++ IeGlobal.Social.ntf g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  IeGlobal.Social.classJUnsupported g ++
  (if g.household.adults.any (fun a => 0 < a.wages) then ["2026 pay taken as 52 equal weekly payments, 39 before 1 October"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees"] else [])
  ++ ["2026 National Training Fund levy (1%, NTF Act 2000 ss. 1, 3, 4(1)) applies by default to liable non-Class-J payroll unless ieNtfLiableEmployment=false or ieNtfPrsiExemption=true (s. 4(4)). Household wage aggregation assumes all included employment has the declared status; company workers share it. Weekly rounding and special employer income-tax agreements under s.4(14) are not represented."]

-- 20 000 (low rate both parts): 15 000 x 8 % + 5 000 x 8,15 % = 1 200 + 407,50 -> 1 607 (2025: 1 585)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prsiEmployer 20000 == 1607 && IeGlobal.Social.prsiEmployer 20000 == 1585
-- year boundary of the threshold: 28 000 a year (538,46 a week) is above 527 (2025: higher rate) and below 552 (2026)
#guard prsiEmployer 28000 == 2250 && IeGlobal.Social.prsiEmployer 28000 == 2849
#guard prsiEmployer 28704 == 2307 && prsiEmployer 28705 == 2953
-- 60 000: 45 000 x 10,25 % + 15 000 x 10,40 % = 4 612,50 + 1 560 -> 6 172 (2025: 6 105)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prsiEmployer 60000 == 6172 && IeGlobal.Social.prsiEmployer 60000 == 6105
#guard prsiEmployerCompany 54808 2 == 4405 && prsiEmployerCompany 54808 1 == 5638

end IeGlobal.Y2026.Social
