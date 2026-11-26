import TwGlobal.Pit

/-!
# Taiwan 2025: employer social insurance (2200)
(official 2025 tables.) 勞工保險條例 art. 13 + 就業保險法: 12.5 % (incl. 1 % employment insurance), employer 70 %: 8.75 %,
insured salary capped at 45,800 a month (549,600 a year); 全民健康保險法 art. 18, 27: 5.17 % × 60 % × (1 + 0.56 average
dependants) = 4.839 %, capped at 219,500 a month; 勞工退休金條例 art. 14: employer 6 %, capped at 150,000 a month.
-/

namespace TwGlobal.Social
open TaxKernel TaxKernel.Global

/-- Explicit ordinarily insured status and full-month coverage, for2025.
Employment Insurance Act arts.5,8,40: UI eligibility is a supplied fact.
Labor Insurance Act arts.13-15; Enforcement Rules27,28-1,33.
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=N0050001
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=N0050002
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=N0050021
The2025salary schedule is Ministry of Labor Order1130087589 under art.14(3):
https://www.bli.gov.tw/Files/24801
Existing inputs without the explicit assessment facts keep their headline result. -/
def ordinaryMonthlyAssessment2025 (g : CanonGlobal) : Bool :=
  g.year == 2025 && (g.raw.getObjValAs? Bool "twOrdinaryLaborInsured").toOption.getD false &&
    (g.raw.getObjValAs? Nat "twInsuredDaysPerMonth").toOption.getD 30 == 30

def ordinaryInsuredMonthly2025 (annual : Int) : Int :=
  if annual <= 0 then 0 else
  let levels : List Int := [28590, 28800, 30300, 31800, 33300, 34800,
    36300, 38200, 40100, 42000, 43900, 45800]
  levels.foldr (fun level acc => if annual <= 12 * level then level else acc) 45800

def laborBaseFor (g : CanonGlobal) (w : Int) : Int :=
  if ordinaryMonthlyAssessment2025 g then 12 * ordinaryInsuredMonthly2025 w
  else min (pos w) 549600

/-- BLI2025ordinary LI11.5% and UI1%, each with employer70%.
Enforcement Rule33 rounds each monthly premium to wholeNTD; then annualise.
Official2025computed tables independently check this calculation:
https://www.bli.gov.tw/Files/24806 and https://www.bli.gov.tw/Files/24812 -/
def laborAmountFor (g : CanonGlobal) (b : Int) : Int :=
  if ordinaryMonthlyAssessment2025 g then
    let monthly := b / 12
    let ui := (g.raw.getObjValAs? Bool "twEmploymentInsured").toOption.getD true
    12 * (divR .halfUp (805 * monthly) BP +
      (if ui then divR .halfUp (70 * monthly) BP else 0))
  else divR .down (875 * b) BP

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then
      if !ordinaryMonthlyAssessment2025 g || g.company.employees <= 0 || g.company.payroll <= 0 then [] else
      let n : Int := g.company.employees
      let q := g.company.payroll / n
      let r := g.company.payroll % n
      let amount := (n-r) * laborAmountFor g (laborBaseFor g q) +
        r * laborAmountFor g (laborBaseFor g (q+1))
      [charge .sscEmployer "勞工保險 + 就業保險 (employer monthly assessment)"
        g.company.payroll id (fun _ => amount) (event := "payroll")
        (level := .social) (bearer := .entity)
        (statute := "勞工保險條例 arts13-15; 施行細則 arts27,28-1,33; 就業保險法 arts5,8,40; MinistryOrder1130087589. BLI2025table https://www.bli.gov.tw/Files/24806 . Declared ordinary insured employees, equal annual wages,12fullmonths; company LI/UI only.")]
      else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer (if ordinaryMonthlyAssessment2025 g then "勞工保險 + 就業保險 (employer monthly assessment)" else "勞工保險 + 就業保險 (employer 8.75 %)") a.wages (laborBaseFor g) (laborAmountFor g) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := if ordinaryMonthlyAssessment2025 g then "勞工保險條例 arts.13-15; 施行細則 arts.27,28-1,33; 就業保險法 arts.5,8,40; Ministry Order1130087589: 2025graded monthly salary and separately rounded LI/UI premiums" else "勞工保險條例 arts. 13, 15; 就業保險法 art. 40"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "全民健康保險 (employer 4.839 %)" a.wages (fun w => min (pos w) 2634000) (fun b => divR .down (4839 * b) 100000) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "全民健康保險法 arts. 18, 27"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "勞工退休金 (employer 6 %)" a.wages (fun w => min (pos w) 1800000) (fun b => divR .down (600 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "勞工退休金條例 art. 14")) }

def families : List Family := [fam0]

def absent : List Absent :=
  [{ oecd := .payroll, why := "No payroll tax in Taiwan" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if ordinaryMonthlyAssessment2025 g then
    (if g.entity == .company then ["Company LI/UI uses equal annual wages and uniform declared insured status for12fullmonths. Company NHI, occupational insurance and private pension remain uncomputed."] else []) ++
    ["2025ordinary LI assessment assumes constant regular monthly wages,12fullmonths and explicit insured status. twEmploymentInsured supplies UI eligibility. Part-time, sheltered and vocational grades, subsidies, changing wages and partial months require separate facts; NHI and private pension retain their existing calculation."]
  else []

#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 600000 }] } } []).map (·.due) == [48090, 29034, 36000]

end TwGlobal.Social
