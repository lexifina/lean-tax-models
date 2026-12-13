import TaxKernel.Global
import R5Common

/-!
# Iraq 2025: employer social security contributions (2200)

Worker Retirement and Social Security Law No. 18 of 2023 (Official Gazette Al-Waqai' Al-Iraqiyya No. 4734, 28 August
2023; Ministry of Justice English edition, moj.gov.iq PDF archived 2025-04-30, `law/moj_law18_2023_social_security_en.pdf`),
in force 90 days after publication (final article):
* art. 14 Second (b)(1): employers' contributions "(12%) twelve per cent of the total wages and allowances the worker
  receives" (8 retirement, 1 injuries, 1 unemployment, 2 health/maternity);
* art. 14 Second (b)(2): "(25%) twenty-five per cent" for private and mixed-sector employers whose profits come from
  selling oil and other hydrocarbons produced in and exported from Iraq;
* art. 14 Second (c): the State contributes 8 %, except under (b)(2) and for foreign workers, where "the employer shall
  bear the rate of the State's contribution" in addition.
Article15First supplies a minimum and five-times-minimum ceiling; the declared2025 profile below implements those bounds on a caller-supplied minimum. The legacy default remains unbounded. Inputs: `oilSector` (true: (b)(2) employer), `nationality` ("foreign": the
employer also bears the State's 8 %). Employee 5 % (art. 14 Second (a)) is not an employer charge.
-/

namespace IqGlobal
open TaxKernel TaxKernel.Global R5Common

def oilSector (g : CanonGlobal) : Bool :=
  match g.raw.getObjValAs? Bool "oilSector" with | .ok b => b | .error _ => false

def foreignWorker (g : CanonGlobal) : Bool :=
  (g.str? "nationality").getD ((g.household.str? "nationality").getD "national") == "foreign"

/-- Employer rate, bp: 12 % or 25 % (art. 14 Second (b)), plus the State's 8 % where the employer bears it ((c)). -/
def employerBp (oil foreign : Bool) : Int :=
  (if oil then 2500 else 1200) + (if oil || foreign then 800 else 0)

def legacySocial : Family :=
  { name := "2200 social security (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      employerOn "اشتراكات صاحب العمل في الضمان الاجتماعي"
        s!"Law 18/2023 art. 14 Second (b)(1) 12 % / (b)(2) 25 %, (c) State's 8 % borne by the employer for oil-sector and foreign workers: {employerBp (oilSector g) (foreignWorker g)} bp"
        (employerBp (oilSector g) (foreignWorker g)) (-1) g }

/-- Law18/2023 art15First sets a floor and five-times-minimum ceiling.
https://www.moj.gov.iq/view.8464/ (official MoJ English translation).
The applicable minimum is supplied, not inferred; the profile excludes a higher
professional minimum and art15Fourth special cases. Twelve constant full months. -/
def article15Minimum (g : CanonGlobal) : Int :=
  (g.raw.getObjValAs? Int "iqStatutoryMonthlyMinimum").toOption.getD 0

def article15Profile (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && article15Minimum g > 0 &&
    (g.raw.getObjValAs? Bool "iqArticle15UniformFullYear").toOption.getD false

def article15AnnualBase (g : CanonGlobal) (w : Int) : Int :=
  max (12*article15Minimum g) (min (pos w) (60*article15Minimum g))

def social : Family :=
  { legacySocial with run := fun args g ts =>
      if !article15Profile g then legacySocial.run args g ts else
      let rate := employerBp (oilSector g) (foreignWorker g)
      if g.entity == .company then
        if g.company.employees == 0 || g.company.payroll <= 0 then [] else
        let n := Int.ofNat g.company.employees
        let q := g.company.payroll/n
        let r := g.company.payroll%n
        [charge .sscEmployer "اشتراكات صاحب العمل في الضمان الاجتماعي" g.company.payroll id
          (fun _ => divR .down (rate*((n-r)*article15AnnualBase g q+r*article15AnnualBase g (q+1))) BP)
          (event := "company workforce") (level := .social) (bearer := .entity)
          (statute := "Law18/2023arts14Second(b)/(c),15First: declareduniformordinaryfull-yearwage; suppliedminimumfloor/5xcap; nohigherprofessionalminimum")]
      else
        (g.household.adults.zipIdx.filter fun (a,_) => a.wages > 0).map (fun (a,k) =>
          charge .sscEmployer "اشتراكات صاحب العمل في الضمان الاجتماعي" a.wages (article15AnnualBase g)
            (fun b => divR .down (rate*b) BP) (event := s!"adult {k+1}") (level := .social) (bearer := .employer)
            (statute := "Law18/2023arts14Second(b)/(c),15First: declaredordinaryfull-yearwage; suppliedminimumfloor/5xcap; nohigherprofessionalminimum")) }

def socialUnsupported (g : CanonGlobal) : List String :=
  if article15Profile g then
    ["Article15 profile: applicable statutory monthly minimum supplied by caller, nominal2025value unverified; no higher professional minimum, twelve months, ordinary qualified workers. Article15Fourth special cases, public permanent staff and Kurdistan schemes are separate; employee/PIT retains prior treatment."]
  else if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
  ["employer social security: English MoJ edition of Law 18/2023; Kurdistan Region schemes and public-sector employers not distinguished"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerBp false false == 1200
#guard employerBp false true == 2000
#guard employerBp true false == 3300


-- provenance: statute (Law 18/2023 art. 15 First, law/moj_law18_2023_social_security_en.txt: "may not be less than the minimum wages ... does not exceed (5) five times the minimum wages"; monthly minimum supplied as 350,000)
/- Monthly minimum 350,000: annual floor 12 × 350,000 = 4,200,000; annual ceiling 12 × 5 × 350,000 = 21,000,000.
Wage 1,234 -> 4,200,000; wage 31,234,567 -> 21,000,000; wage 10,000,001 -> 10,000,001 (inside the range). -/
#guard (let g : CanonGlobal := { (default : CanonGlobal) with year := 2026, raw := Lean.Json.mkObj [("iqStatutoryMonthlyMinimum", (350000 : Int))] }
  (article15AnnualBase g 1234, article15AnnualBase g 31234567, article15AnnualBase g 10000001)) == (4200000, 21000000, 10000001)

end IqGlobal
