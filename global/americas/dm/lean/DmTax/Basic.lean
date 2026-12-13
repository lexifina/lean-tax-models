import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Dominica: income tax of a resident individual and the employee's Social Security contribution, 2025

Sources (dominica.gov.dm "Laws of Dominica" search, the Inland Revenue Division's links; files in `dm/law/`):
* Income Tax Act Chap. 67:01 (Revised Laws 1990, scanned PDF of 2008, OCR checked): s. 47 "A resident individual shall
  be entitled to an allowance of twelve thousand dollars irrespective of the nature of his income"; s. 61 and the Fifth
  Schedule (rates).
* Amending Acts (text layers): Act 15 of 2007 (Fifth Schedule 18/28/38 %, from 1 January 2008); Act 9 of 2008 s. 3
  (s. 47 "eighteen" -> "twenty") and s. 4: Fifth Schedule para. 1 "(a) for every dollar of the first 20,000 ... 16% (b)
  for every dollar of the next 30,000 ... 26% (c) for every dollar over 50,000 ... 36%" from 1 January 2009; Act 7 of
  2014 s. 4 (s. 47 "twenty" -> "twenty-five", from 1 January 2015); Act 6 of 2018 s. 11 (s. 47 "twenty-five" ->
  "thirty"; s. 1(4): "Section 11 is deemed to have come into force on the 1st day of January, 2018"); Acts 13/2015,
  3/2020 (rental rate, Fifth Schedule para. 3), 13/2021 (residential rent exempt), 18/2023 (returns): no change to
  para. 1 or s. 47. These are all the "Income Tax (Amendment)" instruments the search lists after 2006.
* Social Security Act Chap.31:01 s.22(1),(3), s.26; Collection of Contributions Regulations,
  reg.3 and the contribution Schedule. The current national DSS AppendixA table:
  "TABLE OF CONTRIBUTION RATES PAYABLE BY EMPLOYERS & EMPLOYEES AS A PERCENTAGE OF INSURABLE EARNINGS";
  "From January2025 ... Employee Contribution6.75%"; "From January2026 ...6.75%".
  Official https://dss.dm/wp-content/uploads/2024/12/Table-of-EE-ER-Contribution-Rates-2012-2031.pdf
  SHA2561a7639fdc0204deb3d1e62c0fec7e46a05ce6440b5704a15682a4a5533c6796e.
  Fixed rates published December2024 for both2025/2026, not indexed annually.
  S.R.O.22/2019 reg.3(b), gazetted20June2019, effective1March2019:
  "by deleting the figure '$6000' and substituting the figure '$7000'".
  Held official americas/dm/law/ss_coll_amend_sro22_2019.pdf,
  SHA256a438d1b8973d2130fb12a6bc5e5e51ae12f8919d3d60b4c6b15d451b3edc107c.
  Rate and ceiling also published by DSS employee contribution page.
  Scope: national ordinary insured employment below pensionable age; special regimes not modelled.
  Existing monthly whole-dollar rounding and age condition retained.
  Global household PIT already uses this contribution; legacy household route corrected here.
-/

namespace DmTax
open TaxKernel

/-- Fifth Schedule para. 1 (Act 9 of 2008). -/
def sched : Schedule := Schedule.ofList [(0, 1600), (20000, 2600), (50000, 3600)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def allowance : Int := 30000

/-- DSS AppendixA2025/2026 employee6.75%; monthly ceiling7000 from SRO22/2019 reg.3(b). -/
def ssMonth (m : Int) : Int := divR .down (675 * min (pos m) 7000) 10000

structure Person where
  ss : Int
  chargeable : Int
  tax : Int

def person (a : Adult) : Person :=
  let w := pos a.wages
  let ss := if a.age ≥ 16 && a.age < 65 then perPeriod 12 ssMonth w else 0
  let assessable := w + pos a.selfEmployment + pos a.pension
  let chargeable := pos (assessable - allowance)
  { ss := ss, chargeable := chargeable, tax := sched.tax Rule.unitDown chargeable }

def out (c : HouseholdLine) : Out :=
  let ps := c.adults.map person
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then
      ["interest, dividends, rents (residential rent exempt, s. 27A) and gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pension exemptions (s. 25(1)(jj),(kk), SRO 4/2009) not modelled"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employed Social Security not modelled"] else [])
  Out.make c "DM" "XCD" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.ss)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.chargeable))), Out.d "socialSecurity" (sumInts (ps.map (·.ss))),
      Out.dStr "note" "individual taxation; s. 47 allowance 30,000 (Act 6/2018); 16/26/36 % at 20,000/50,000 (Act 9/2008); Social Security6.75% to7000/month (DSS AppendixA2025/2026; SRO22/2019 reg3)"])
    (unsupported := unsup ++ ["Social Security: ordinary employee rate6.75% and7000monthly ceiling for2025/2026; monthly whole-dollar rounding; special contribution regimes not modelled",
      "mortgage and other deductions (ss. 48-48C) need inputs"])

def country : Country := { code := "DM", name := "Dominica (Income Tax Act Chap. 67:01)", currency := "XCD", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 20000 = 3200
#guard sched.tax Rule.unitDown 50000 = 11000
#guard ssMonth 6000 = 405
#guard ssMonth 7000 = 472
#guard ssMonth 9000 = 472

end DmTax
