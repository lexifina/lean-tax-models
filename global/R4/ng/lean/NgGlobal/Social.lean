import R4Common
import TaxKernel.Global2

/-! # NG 2025: Social (P3-P7; generated from specs/pkgs/ng.json)

Industrial Training Fund contribution (1 % of total annual payroll) (Industrial Training Fund (Amendment) Act 2011 (Act No. 19, Official Gazette No. 108 of 22 June 2011) s. 6 substituting s. 6 of Cap. I9 (itf.gov.ng PDF, archived copy, OCR) [text version: Act No. 19 of 2011 as gazetted (Official Gazette No. 108, 22 June 2011)]): new s. 6 (1): 'Every employer having either 5 or more employees in his establishment, or having less than 5 employees but with a turnover of N50m and above per annum, shall, in respect of each calendar year ... contribute to the Fund one per centum of his total annual payroll.' 'payroll' = basic pay, allowances and other emoluments. the five-employee test of s. 6 (1) is applied through kernel 2.6.0 employer facts (companies := true). Worked cases (hand): wages N1 000 000, employer of 10 -> N10 000; of 3 -> nothing (turnover branch not read); no headcount -> N10 000 (presumed); company payroll N1 000 000 with 40 employees -> N10 000; with 4 -> nothing. the second branch (fewer than five employees, turnover N50 m and above) is applied through kernel 2.7.0 employer turnover (adult 'employerTurnover'; a company's own 'turnover'); an employer with fewer than five employees whose turnover is not given gets no charge and is listed (incomplete). Worked cases (hand): employer of 3 with turnover N60 m -> N10 000; with N40 m -> nothing; turnover not given -> listed; company of 4 with turnover N50 000 000 -> N10 000 (inclusive), N49 999 999 -> nothing, not given -> listed.

Employees' Compensation Fund (NSITF), employer contribution (1 % of monthly payroll) (Employees' Compensation Act 2010 (No. 13) s. 33 (1)-(2) (gazette copy on nsitf.gov.ng, archived copy) [text version: Employees' Compensation Act 2010 (No. 13) as gazetted]): s. 33 (1): 'Every employer shall, within the first 2 years of the commencement of this Act, make a minimum monthly contribution of 1.0 per cent of the total monthly payroll into the Fund'; (2): the Board shall make regulations prescribing risk classes and assessment rates. -/

namespace NgGlobal
open TaxKernel TaxKernel.Global


def itfLevy : EmployerLevy := { name := "Industrial Training Fund contribution (1 % of total annual payroll)", level := .central, companies := true, rules := [{ rateBp := 100, tests := [.employeesAtLeast 5], ifUnknown := .presume, statute := "Industrial Training Fund (Amendment) Act 2011 s. 6 (1): 1 % of the total annual payroll of an employer with five or more employees (model presumption when the headcount is not given: in scope)" }, { rateBp := 100, tests := [.employeesAtMost 4, .turnoverAtLeast 50000000], ifUnknown := .gradeC, statute := "Industrial Training Fund (Amendment) Act 2011 s. 6 (1): 1 % of the total annual payroll of an employer with fewer than five employees and a turnover of N50 m or more a year" }] }

def itf : Family :=
  itfLevy.family

def itfT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t0\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t0\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 1000000, \"employerEmployees\": 10}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((itf.run [] itfT0 []).map (·.due)) == [10000]
def itfT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 1000000, \"employerEmployees\": 3}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((itf.run [] itfT1 []).map (·.due)) == []
def itfT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t2\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t2\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 1000000}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((itf.run [] itfT2 []).map (·.due)) == [10000]
def itfT3 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c3\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"payroll\": 1000000, \"employees\": 40}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((itf.run [] itfT3 []).map (·.due)) == [10000]
def itfT4 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c4\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"payroll\": 1000000, \"employees\": 4}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((itf.run [] itfT4 []).map (·.due)) == []
def itfT5 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t5\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t5\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 1000000, \"employerEmployees\": 3, \"employerTurnover\": 60000000}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((itf.run [] itfT5 []).map (·.due)) == [10000]
def itfT6 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t6\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t6\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 1000000, \"employerEmployees\": 3, \"employerTurnover\": 40000000}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((itf.run [] itfT6 []).map (·.due)) == []
def itfT7 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c7\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"payroll\": 1000000, \"employees\": 4, \"turnover\": 50000000}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((itf.run [] itfT7 []).map (·.due)) == [10000]
def itfT8 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c8\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"payroll\": 1000000, \"employees\": 4, \"turnover\": 49999999}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((itf.run [] itfT8 []).map (·.due)) == []

def nsitfBase : Family :=
  R4.payrollCapFamily .sscEmployer "Employees' Compensation Fund (NSITF), employer contribution (1 % of monthly payroll)" 100 (-1) "Employees' Compensation Act 2010 (No. 13) s. 33 (1)-(2) (gazette copy on nsitf.gov.ng, archived copy) [text version: Employees' Compensation Act 2010 (No. 13) as gazetted]" (level := .social)

/-- Employees' Compensation Act2010(No13) s3: this Act shall not apply to any member of the armed forces of the Federal Republic of Nigeria other than a person employed in a civilian capacity. National scope on2025/2026 keys. The final declared non-civilian status applies uniformly to this entity's represented pay; mixed payroll not computed. Gazette20December2010 pA1287, https://nsitf.gov.ng/resources#acts . Both read NTA2025 versions leave ECA outside repeal/amendment lists; other later2026 enactments unread. Ordinary contribution rate not revalidated. Generated from R4/specs/pkgs/ng.json scope. -/
def nsitf : Family :=
  { nsitfBase with
    run := fun args g prev =>
      if (g.year == 2025 || g.year == 2026) && (g.raw.getObjValAs? Bool "ngArmedForcesNonCivilian").toOption.getD false then []
      else nsitfBase.run args g prev }

def nsitfT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((nsitf.run [] nsitfT []).map (·.due)) == [10000]

/-- NHIA Act2022 No17 s59: employer means an employer with five or more employees; this threshold only selects a potential-employer warning. Section31(1)(a): formal sector shall be paid by the employers and employees at rates determined by the Councils of the various State health insurance schemes. Section13(3)-(4) provides the federal civil-service scheme and operational guidelines. No applicable scheme tariff is modelled for2025/2026; both keys list the uncomputed contribution. No positive rate, scheme eligibility or actual payment is inferred. Gazette24May2022, commencement19May2022; official https://www.nhia.gov.ng/wp-content/uploads/2024/03/NHIA-Act-2022-Gazetted-Copy.pdf SHA256bb278b1aa124d4f80b06dceb7d3178bcc78b18a95c4e5cfbf5374140012e0a11. Generated from NG unsupported country input through -/
def nhiaPotentialEmployer (g : CanonGlobal) : Bool :=
  if g.entity == .company then
    let n := (companyEmployer g).employees
    g.company.payroll > 0 && (n < 0 || n >= 5)
  else
    g.household.adults.zipIdx.any fun ai =>
      let n := (employerOf g ai.2).employees
      ai.1.wages > 0 && (n < 0 || n >= 5)

def nhiaNotes (g : CanonGlobal) : List String :=
  if nhiaPotentialEmployer g then ["2200 National Health Insurance Authority contribution (employer): not computed. NHIA Act2022 ss13(3)-(4),31(1)(a),32(1),59 require applicable federal/State/FCT scheme, approved contribution rate and salary basis. No scheme tariff is modelled for2025/2026; compulsory health-insurance participation does not establish a uniform payroll rate. Headcount alone does not select a tariff."] else []

def socialNotes (g : CanonGlobal) : List String :=
  itfLevy.unknown g ++ nhiaNotes g

end NgGlobal
