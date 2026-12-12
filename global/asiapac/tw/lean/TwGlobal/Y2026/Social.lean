import TwGlobal.Model
import TwGlobal.Y2026.Pit.Basic

/-!
# Taiwan 2026: employer social insurance (2200; builder X2, research tw 11, reviewer R14, B)
PwC Taiwan corporate other taxes (20.8.2026): labour insurance 11.5 % + employment insurance 1 %, employer 70 % (8.75 %), top grade 45,800
a month, unchanged; National Health Insurance 5.17 % x 60 % x 1.56 = 4.839 % of the insured salary, rate and dependants unchanged, the
monthly cap 313,000 (3,756,000 a year), already effective in 2025 and retained by the 2026 official schedule; labour pension 6 % up to 150,000 a month, unchanged.
Occupational accident insurance is still not modelled (as in 2025). The owner correction below adds the
official 115 monthly LI/EI assessment for explicitly insured household employees. Other calculations retain
the earlier basis above. The declared single-employee company branch below computes LI/EI;
an explicit complete per-employee schedule also supports multiple employees.
Other company social contributions remain uncomputed.
-/

namespace TwGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

/-- Declared ordinary coverage, full months and constant annual pay: same input
conditions as the 2025 assessment, explicitly selected by the 2026 rule key.
LI Act arts. 13-15, Enforcement Rules arts. 27, 28-1, 33; EI Act arts. 5, 8, 40.
BLI 115 tables: 「自115年1月1日起適用」; ordinary 「第1級 29,500」;
「投保單位負擔70%」, combined LI11.5% + EI1%; LI-only also11.5% under
行政院91年12月27日院臺勞字第0910061906號函 (BLI table footnote2).
Combined 30-day employer amount at29,500: 「2,582」; LI-only: 「2,375」.
https://www.bli.gov.tw/Files/25697 SHA256 88d5fc51b48180d6c2db9c9e825342033ee26e60c53e920776fe0a73a027ae37
https://www.bli.gov.tw/Files/25694 SHA256 379438215e885a34180ed05222a15c42043686c5f4dbe513e3253dd87b8d4a6d
Generated through owners/TW/tools/generate_employer26.py. -/
def ordinaryAssessment (g : CanonGlobal) : Bool :=
  g.year == 2026 && TwGlobal.Social.ordinaryMonthlyAssessment2025 { g with year := 2025 }

def laborBaseFor (g : CanonGlobal) (annual : Int) : Int :=
  if !ordinaryAssessment g then min (pos annual) 549600 else
  if annual <= 0 then 0 else
  let levels : List Int := [29500, 30300, 31800, 33300, 34800, 36300,
    38200, 40100, 42000, 43900, 45800]
  12 * levels.foldr (fun level acc => if annual <= 12 * level then level else acc) 45800

def laborAmountFor (g : CanonGlobal) (b : Int) : Int :=
  if ordinaryAssessment g then
    -- Only the existing separate-component rounding is shared; the base uses the 115 table above.
    TwGlobal.Social.laborAmountFor { g with year := 2025 } b
  else divR .down (875 * b) BP

def ordinaryEvidence : String :=
  "2026 LI Act13-15, Rules27/28-1/33; EI Act5/8/40; MOL1140091863; BLI115 tables Files/25697,25694. Declared ordinary LI status and supplied EI eligibility; constant wages and12fullmonths. Part-time/sheltered/vocational grades, changing pay, partial months and subsidies require separate facts. Household employer LI/EI only; NHI/pension calculations retained."

/-- LI Act arts. 14-15; Enforcement Rules arts. 27, 28-1, 33.
「按被保險人之月薪資總額」; 「投保單位負擔70%」; 「每月以三十日計算」.
One declared employee removes the need to infer a wage distribution from payroll.
Explicit monthly pay represents constant regular wages over twelve full insured months.
The official 115 grades and separately rounded LI/EI amounts above apply unchanged.
Generated through owners/TW/tools/generate_company26.py. -/
def companyAssessment (g : CanonGlobal) : Bool :=
  ordinaryAssessment g && g.company.employees == 1 &&
    (g.raw.getObjValAs? Bool "twEmploymentInsured").toOption.isSome &&
    (g.raw.getObjValAs? Nat "twInsuredDaysPerMonth").toOption == some 30 &&
    (match (g.raw.getObjValAs? Int "twMonthlyRegularPay").toOption with
      | some monthly => monthly > 0 && g.company.payroll == 12 * monthly
      | none => false)

def companyEvidence : String :=
  "2026 LI Act14-15; Rules27/28-1/33; EI Act5/8/40. BLI115 Files/25697,25694, effective2026-01-01 (MOL1140091863). Exactly one employee; explicit ordinary LI and EI status,30days per month,positive constant monthly pay,annual payroll=12*monthly pay. Company LI/EI only; occupational insurance,NHI,pension,multiple employees,changing wages and partial years require separate assessment."

/-- 全民健康保險法 arts. 18-19, 27: « 第一類至第三類被保險人及其眷屬之保險費，依被保險人之投保金額及保險費率計算之 »;
the insured amount is the grade of the 投保金額分級表 (MOHW order 衛部保字第1140153424號, in force 2026-01-01:
29,500 to 313,000, `TwTax26.nhiGrades`) at or above the monthly pay. The insured unit pays 60 % of 5.17 % for the
insured and the average 0.56 dependants, rounded to the dollar each month (grade 30,300: 1,466). Twelve equal
months of the annual wages. -/
def nhiEmployerAnnual (w : Int) : Int :=
  if w <= 0 then 0 else
  12 * divR .halfUp (TwTax26.gradeOf TwTax26.nhiGrades ((w + 11) / 12) * 517 * 60 * 156) 100000000

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then
      if TwGlobal.Social.companyEmployeeSchedulePresent g then
        TwGlobal.Social.companyEmployeeCharges g laborBaseFor laborAmountFor else
      if !companyAssessment g then [] else
      [charge .sscEmployer "勞工保險 + 就業保險 (employer monthly assessment)"
        g.company.payroll (laborBaseFor g) (laborAmountFor g) (event := "payroll")
        (level := .social) (bearer := .entity) (statute := companyEvidence)]
      else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer (if ordinaryAssessment g then "勞工保險 + 就業保險 (employer monthly assessment)" else "勞工保險 + 就業保險 (employer 8.75 %)") a.wages (laborBaseFor g) (laborAmountFor g) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := if ordinaryAssessment g then ordinaryEvidence else "勞工保險條例 arts. 13, 15; 就業保險法 art. 40; 2026: unchanged (11.5 % + 1 %, employer 70 %, top grade 45,800 a month; PwC Taiwan corporate other taxes 20.8.2026, research tw 11, reviewer R14, B)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "全民健康保險 (employer 4.839 %)" a.wages (fun w => min (pos w) 3756000) (fun _ => nhiEmployerAnnual a.wages) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "全民健康保險法 arts. 18, 27; 2026: 5.17 % x 60 % x 1.56 = 4.839 % unchanged, insured salary cap313000/month retained: MOHW1140153424 (2025-12-12), effective2026-01-01; already313000 under2025order1130154547. Monthly premium on the grade of the 投保金額分級表 (arts. 18-19), rounded to the dollar, twelve equal months. Earlier note: annual ungraded employer approximation; monthly grading/rounding not implemented"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "勞工退休金 (employer 6 %)" a.wages (fun w => min (pos w) 1800000) (fun b => divR .down (600 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "勞工退休金條例 art. 14; 2026: 6 % up to 150,000 a month unchanged (PwC Taiwan corporate other taxes 20.8.2026, research tw 11, reviewer R14, B)")) }

def families : List Family := [fam0]

private def one (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := w }] } }

-- NHI by grade: 50,000 a month is grade 50,600: 2,449 a month; 29,501 a month is grade 30,300: 1,466 a month
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] (one 600000) []).map (·.due) == [48090, 29388, 36000]
#guard nhiEmployerAnnual 354012 == 17592
#guard (fam0.run [] (one 3756000) []).map (·.due) == [48090, 181752, 108000]
#guard (fam0.run [] (one 5000000) []).map (·.due) == [48090, 181752, 108000]
#guard (fam0.run [] (one 2634000) []).map (·.due) == [48090, 127464, 108000]

end TwGlobal.Y2026.Social
