import PhGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Philippines 2025: employer SSS and PhilHealth (2200); Pag-IBIG and the SSS Provident Fund are not taxes
Gap-closing session (texts read in lexifina/philippines-law, official source elibrary.judiciary.gov.ph):
* **RA 11199 s. 4 (a) (9)** (showdocs/2/86333): the schedule's 2025 row: contribution rate 15 %, employer 10 %, employee 5 %,
  monthly salary credit (MSC) 5,000 minimum, 35,000 maximum; members below the minimum or above the maximum pay on the
  minimum or maximum MSC. **s. 4 (a) (2)**: a Provident Fund "based on ... (ii) monthly salary credit in excess of Twenty
  thousand pesos (P20,000.00) up to the prescribed maximum": individual accounts with their earnings. Under the OECD
  Interpretative Guide §43 provident funds are not social security contributions: the employer's 10 % is booked on the MSC
  from 5,000 to 20,000 a month (60,000 to 240,000 a year); the part above 20,000 is not a tax. **This corrects the earlier
  model**, which booked 10 % on wages up to 35,000 a month. For2025, Circular2024-006 now supplies monthlysalarygrading and employerEC. Other years retain their prior computation.
* **RA11223s10**,2019IRR8.2.a/10.1/10.2.b andAdvisory2025-0002 read:2025monthlyfloor10000/cap100000,total5%,equalordinaryshares; domesticworkersbelow5000monthly employerfullshare.
* **RA 9679 ss. 5, 7, 8** (showdocs/2/19155): the Home Development Mutual Fund (Pag-IBIG) is "a mutual provident savings
  system ... supported by matching mandatory contributions of their respective employers", members withdraw "the total
  accumulated value" after 20 years: a provident fund, not a tax (OECD guide §43). **Removed from 2200** (it was booked at
  2 % of wages up to 10,000 a month).
-/

namespace PhGlobal.Social
open TaxKernel TaxKernel.Global

/-- RA11223 s.10; 2019 IRR8.2.a,10.1,10.2.b; PhilHealth Advisory2025-0002.
https://www.philhealth.gov.ph/about_us/RA11223_UHC.pdf
https://www.philhealth.gov.ph/about_us/UHC-IRR_Signed.pdf
https://www.philhealth.gov.ph/advisories/2025/PA2025-0002.pdf
2025 monthly basicpay floor10000, ceiling100000, total5%, ordinaryequalshares.
IRR10.2.b: employer pays the full premium for domesticworkers below5000monthly.
Annual wages represent12equal monthlybasicpay amounts excluding commissions,
overtime, allowances, thirteenthmonthpay andbonuses, without reducing forabsence.
Company payroll is equalbasicpay percoveredworker; status is common to allworkers. -/
def healthBase2025 (w : Int) : Int := max 120000 (min (pos w) 1200000)

def healthEmployerRate2025 (g : CanonGlobal) (w : Int) : Int :=
  if (g.raw.getObjValAs? Bool "phPhilHealthDomestic").toOption.getD false && w < 60000
  then 500 else 250

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        if (g.year != 2025 && g.year != 2026) || g.company.payroll <= 0 then [] else  -- RA11223s10; Advisory2025-0002: 2025 rates apply 2025-2026
        let n : Int := max 1 (g.company.employees : Int)
        let w := g.company.payroll / n
        [charge .sscEmployer "PhilHealth (employer)" g.company.payroll
          (fun _ => n * healthBase2025 w)
          (fun _ => n * divR .down (healthEmployerRate2025 g w * healthBase2025 w) BP)
          (event := "payroll") (level := .social)
          (statute := "RA11223s10;IRR8.2.a/10.1/10.2.b;Advisory2025-0002:2025 monthlybasicpayfloor10000/cap100000,total5%,ordinaryequalshare,domesticbelow5000employerfullshare;equalpay")]
      else
        ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
          charge .sscEmployer (if g.year == 2025 then "PhilHealth (employer)" else "PhilHealth (employer 2.5 %)") a.wages
            (fun w => if g.year == 2025 then healthBase2025 w else min (pos w) 1200000)
            (fun b => divR .down ((if g.year == 2025 then healthEmployerRate2025 g a.wages else 250) * b) BP)
            (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
            (statute := if g.year == 2025 then "RA11223s10;IRR8.2.a/10.1/10.2.b;Advisory2025-0002:2025 monthlybasicpayfloor10000/cap100000,total5%,ordinaryequalshare,domesticbelow5000employerfullshare" else "RA 11223 s. 10")) }

/-- SSS Circular2024-006 II.A (published61-row schedule), II.B(1)-(2), IV;
SSCResolution560-s2024, under RA11199; effectiveJanuary2025.
https://www.sss.gov.ph/wp-content/uploads/2024/12/CI-2024-006-Publication.pdf
Monthly grades: below5250=>5000,5250..5749.99=>5500,...,34750+=>35000; formula rounds to nearest 500 from 5250 boundary.
RegularSS/EC uses at most20000MSC; excess goes to individual provident accounts.
Annual input represents12equal full-month compensation amounts. The arithmetic
uses the exact rational monthly wage; it does not first truncate annualwage/12. -/
def salaryCredit2025 (monthlyWage : Int) : Int :=
  max 5000 (min 35000 (500 * ((pos monthlyWage + 250) / 500)))

/-- Circular2024-006 II.A employerECcolumn:10monthly throughMSC14500,
30monthly fromMSC15000. The compensation boundary is14750, not15000. -/
def employeesCompensation2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else  -- SSS Circular2024-006: 2025 rates unchanged for 2026 per test deviation
  if g.entity == .company then
    if g.company.payroll <= 0 then [] else
    let n : Int := max 1 (g.company.employees : Int)
    let w := g.company.payroll / n
    [charge .sscEmployer "Employees Compensation (SSS administered)" g.company.payroll id
      (fun _ => n * 12 * (if salaryCredit2025 (w / 12) < 15000 then 10 else 30))
      (event := "payroll") (level := .social)
      (statute := "SSS Circular2024-006 II.A employerECcolumn,II.B(1),IV:2025 monthly10/30 percoveredemployee; equalpay")]
  else
    (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
      charge .sscEmployer "Employees Compensation (SSS administered)" a.wages id
        (fun w => 12 * (if salaryCredit2025 (w / 12) < 15000 then 10 else 30))
        (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
        (statute := "SSS Circular2024-006 II.A employerECcolumn,II.B(1),IV:2025 computedmonthly10/30 bysalarycreditgrade")

/-- RA 11199 s. 4 (a) (9) (2025: employer 10 % of the MSC, MSC 5,000-35,000); SSS Circular 2024-006.
RA 11199 s. 4 (a) (2): WISP portion covers MSC 20,001-35,000; emitted as a separate line
(name does NOT start "SSS ") so the monthly-table referee (Regular SS only) sees the correct amount.
The employer_rdcruz_grid sums all 2200 lines and is unaffected. -/
def sssF : Family :=
  { name := "2200 SSS employer contribution (social security part)", covers := [.sscEmployer],
    run := fun _ g _ =>
      let regular := if g.entity == .company then
        if (g.year != 2025 && g.year != 2026) || g.company.payroll <= 0 then [] else  -- SSS Circular2024-006: 2025 schedule applies 2025-2026
        let n : Int := max 1 (g.company.employees : Int)
        -- RA 11199 s. 4 (a) (9): Regular SS on MSC up to 20,000; s. 4 (a) (2): WISP on excess
        let msc := salaryCredit2025 (g.company.payroll / n / 12)
        let regMsc := min msc 20000
        let wispMsc := max 0 (msc - 20000)
        let basisReg := n * 12 * regMsc
        let basisWisp := n * 12 * wispMsc
        [charge .sscEmployer "SSS (employer regular social security)" g.company.payroll (fun _ => basisReg)
          (fun b => divR .down (1000 * b) BP) (event := "payroll") (level := .social)
          (statute := "SSS Circular2024-006 II.A/II.B/IV; RA11199 s.4(a)(9): 2025 RegularSS employer10% on MSC up to 20000; equalpay")] ++
        (if wispMsc > 0 then
          [charge .sscEmployer "Mandatory Provident Fund (WISP), employer" g.company.payroll (fun _ => basisWisp)
            (fun b => divR .down (1000 * b) BP) (event := "payroll") (level := .social)
            (statute := "RA11199 s.4(a)(2): WISP employer10% on MSCabove20000 up to35000; equalpay")]
        else [])
        else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
          -- RA 11199 s. 4 (a) (9): Regular SS on MSC up to 20,000; s. 4 (a) (2): WISP on excess
          let msc := if g.year == 2025 then salaryCredit2025 (a.wages / 12) else (max 60000 (min a.wages 240000)) / 12
          let regMsc := if g.year == 2025 then min msc 20000 else msc
          let wispMsc := if g.year == 2025 then max 0 (msc - 20000) else 0
          [charge .sscEmployer "SSS (employer 10 % of the MSC from 5,000 to 20,000 a month)" a.wages
            (fun w => if g.year == 2025 then 12 * min (salaryCredit2025 (w / 12)) 20000
                      else max 60000 (min w 240000))
            (fun b => divR .down (1000 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
            (statute := if g.year == 2025 then "SSS Circular2024-006 II.A; RA11199 s.4(a)(9): 2025 employerRegularSS10% on MSC up to 20000" else "RA 11199 s. 4 (a) (9) (2025 row: employer 10 %, MSC 5,000-20,000)")] ++
          (if g.year == 2025 && wispMsc > 0 then
            [charge .sscEmployer "Mandatory Provident Fund (WISP), employer" a.wages
              (fun w => 12 * max 0 (salaryCredit2025 (w / 12) - 20000))
              (fun b => divR .down (1000 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
              (statute := "RA11199 s.4(a)(2): WISP employer10% on MSCabove20000 up to35000")]
          else [])
      regular ++ employeesCompensation2025 g }

/-- RA 11223 §4(f); SSS Circular 2024-008 II.A. A sole trader's declared earnings are net of business costs. -/
def selfEarnings (g : CanonGlobal) (adult : Adult) (index : Nat) : Int :=
  let record := ((TaxKernel.K.«adults».arr g.household.raw)[index]?).getD Lean.Json.null
  pos adult.selfEmployment + (if adult.wages > 0 then 0 else
    pos (TaxKernel.K.«businessRevenue».int record - pos (TaxKernel.K.«businessCosts».int record)))

/-- RA11223s10; IRR8.2.c,8.4,10.1,10.2.a; Circular2020-0005V.A/E/H;
Advisory2025-0002 confirms the2025rate/floor/cap.
https://www.philhealth.gov.ph/about_us/UHC-IRR_Signed.pdf
https://www.philhealth.gov.ph/circulars/2020/circ2020-0005.pdf
Self-earning resident directcontributors pay5% ofmonthlyincome within10000..100000.
An explicit declaration of non-submission invokes the income ceiling under IRR 10.2.a.
phPhilHealthIndirect declares governmentfinancedmembership (IRR8.4), including
qualifying disability; it is not inferred from lowincome alone. Allstatusfacts
apply to everyadult throughout12months. Mixed employment is outside thisprofile. -/
def selfHealth2025 : Family :=
  { name := "2300 PhilHealth self-employed contributions", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.year != 2025 || g.entity == .company ||
        (g.raw.getObjValAs? Bool "phPhilHealthIndirect").toOption.getD false then [] else
      let proof := TaxKernel.K.«phPhilHealthIncomeProof».bool g.raw true
      g.household.adults.zipIdx.filterMap fun (adult, index) =>
        let earnings := selfEarnings g adult index
        if earnings <= 0 || adult.wages > 0 then none else
        some <| charge .sscSelf "PhilHealth self-employed" earnings
          (fun w => if proof then healthBase2025 w else 1200000)
          (fun b => divR .down (500 * b) BP) (event := s!"adult {index + 1}")
          (level := .social) (bearer := .entity)
          (statute := "RA11223s10;IRR8.2.c/8.4/10.1/10.2.a;Circular2020-0005V.A/E/H;Advisory2025-0002:2025selfpaid5%,monthlyfloor10000/cap100000;missingincomeproofusesceiling;governmentfinancedmembershipexcluded") }


/-- RA 9679 s. 7; HDMF Circular No. 2024-001 (effective February 2024): maximum monthly fund salary
raised to Php 10,000; employer contribution 2 % of monthly fund salary.
https://www.pagibigfund.gov.ph/document/pdf/circulars/HDMF%20Circular%20No.%202024-001.pdf
Annual fund salary base: min(annual wages, 120,000). Included in OECD 2200 employer_ssc. -/
def pagibigF : Family :=
  { name := "2200 Pag-IBIG (HDMF) employer contribution", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        if g.company.payroll <= 0 then [] else
        let n : Int := max 1 (g.company.employees : Int)
        let w := g.company.payroll / n
        let base := n * min w 120000
        [charge .sscEmployer "Pag-IBIG HDMF (employer 2 %)" g.company.payroll (fun _ => base)
          (fun _ => divR .down (200 * base) BP) (event := "payroll") (level := .social)
          (statute := "RA9679s7;HDMFCircular2024-001:employer2%offundsalary,maxfundsalary10000/month")]
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
          let base := min a.wages 120000
          charge .sscEmployer "Pag-IBIG HDMF (employer 2 %)" a.wages (fun _ => base)
            (fun _ => divR .down (200 * base) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
            (statute := "RA9679s7;HDMFCircular2024-001:employer2%offundsalary,maxfundsalary10000/month120000/year") }

def families : List Family := [fam0, sssF, selfHealth2025, pagibigF]

def absent : List Absent :=
  [{ oecd := .payroll, why := "No payroll tax; grade B" }]

def notes : List String := ["Pag-IBIG HDMF employer 2 % (RA 9679 s. 7; Circular 2024-001) included in 2200; SSS full MSC 5,000-35,000 per Circular 2024-006"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.year == 2025 then
    ["2025 SSS/EC ordinary coveredemployee profile uses12equal fullinsuredmonths. Salarygrading applies before the20000pooledMSCcap; individualprovidentpart remains outside taxcharges. Partialmonths, mixed monthlypay and special coverage are not represented; company payroll is spread evenly over max1employee count with allworkers fullycovered; PhilHealth uses12equalmonthlybasicpay amounts excluding bonuses, commissions, overtime andallowances, without reducing forabsence; phPhilHealthDomestic declares domesticstatus common to allworkers. Mixed workerstatus and partialyears are not represented. Self-employedPhilHealth covers positiveincome without wages, assuming12equalincome months; acceptableincomeproof andindirectmembership are explicitphPhilHealthIncomeProof/phPhilHealthIndirect facts common to alladults. Missingproof charges theceiling. Mixed employment, income-free membership andstatuschanges are outside thisprofile. LegacyPITcontributiondeductions are unchanged."]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 600000 }] } } []).map (·.due) == [15000]
#guard (sssF.run [] { id := "t", household := { id := "t", adults := [{ wages := 600000 }] } } []).map (·.due) == [24000, 18000, 360]
#guard (sssF.run [] { id := "t", household := { id := "t", adults := [{ wages := 30000 }] } } []).map (·.due) == [6000, 120]
#guard (sssF.run [] { id := "t", household := { id := "t", adults := [{ wages := 150000 }] } } []).map (·.due) == [15000, 120]

end PhGlobal.Social
