import NiGlobal.Pit
import TaxKernel.Global2.Employer
import TaxKernel.Keys

/-!
# Nicaragua 2025: employer INSS contributions, Régimen Integral (2200)

Source: Decreto Presidencial N° 06-2019 (31 Jan 2019, La Gaceta N° 21 of 1 Feb 2019), reforming Decreto 975
(Reglamento General de la Ley de Seguridad Social); copy on leybook.com (doc 22702, fetched 2026-11-21,
`ni/law/decreto_06_2019_leybook22702.pdf`). **Art. 11 (2)**, Régimen Integral, from 1 February 2019: IVM "A cargo del
empleador: 13.50%, para los empleadores que tengan 50 trabajadores o más; 12.50%, para los empleadores que tengan menos
de 50 trabajadores"; Riesgos Profesionales "A cargo del empleador: 1.50%"; Víctimas de Guerra "A cargo del empleador:
1.50%"; Enfermedad y Maternidad "A cargo del Empleador 6.00%". Total 22.5 % (50 workers or more) or 21.5 %.
**Art. 16**: "A partir del 1 de Febrero de 2019 no existirá límite máximo para la remuneración" (no ceiling).
Companies: by `employees` (50 or more: 22.5 %; a company without a head count is taken as below 50). Households:
per-worker `employerEmployees`; when unknown the lower band is assumed and disclosed. The INSS Consejo Directivo resolution 1/325 of 28 January 2019, art. 11(2), confirms the inclusive headcount boundary; no new annual rate. 

INATEC (3000): consolidated Ley 582 arts. 34–36 (La Gaceta 72, 21 April 2022, p. 4313): employer's contribution on eligible wages, not a levy on average employee pay. Art. 36 specifies the remaining payroll of the Education and Health Ministries, not all education or health establishments. Ley N°. 1092, Ley del Digesto Jurídico Nicaragüense de la Materia de Educación (approved 9 November 2021, La Gaceta N°. 72, 21 April 2022, p. 4210), art. 4 and annex III item 115 list Decreto 40-94 as historical. The two indexed ministry categories identify the employer, not any individual employee's eligibility.
-/

namespace NiGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon NiGlobal

def rateBp (big : Bool) : Int := if big then 2250 else 2150
def inss (big : Bool) : Contribution := { name := "INSS Régimen Integral (empleador)", sched := Schedule.flat (rateBp big) }
def inssStatute : String := "Decreto 975 art. 11 (2) as reformed by Decreto 06-2019: IVM 13.5 % (50+ workers) / 12.5 %, RP 1.5 %, VG 1.5 %, EM 6 %; art. 16 no ceiling"
private def employeeCount? (g : CanonGlobal) (index : Nat) : Option Nat := do
  let .num number ← ((adultJson g index).getObjVal? TaxKernel.K.«employerEmployees».name).toOption | none
  let scale := (10 : Int) ^ number.exponent
  guard (number.mantissa > 0 && number.mantissa % scale == 0)
  return (number.mantissa / scale).toNat

def sizeNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  let earners := g.household.adults.zipIdx.filter fun (adult, _) => adult.wages > 0
  let missing := earners.filter fun (_, index) => (employeeCount? g index).isNone
  if missing.isEmpty then [] else if missing.length == earners.length then
    ["INSS employer 21.5 % (employer with fewer than 50 workers assumed; 22.5 % from 50)"]
  else missing.map fun (_, index) => s!"INSS employer: adult {index + 1} has no valid employer headcount; the lower Régimen Integral band was used."

def sscF : Family :=
  { name := "2200 INSS employer (Régimen Integral)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        [charge .sscEmployer "INSS Régimen Integral (empleador)" g.company.payroll id
          (fun _ => payrollAmount (fun w => (inss (decide (50 ≤ g.company.employees))).amount w) g.company)
          (event := "payroll") (level := .social) (bearer := .entity) (statute := inssStatute)]
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
          charge .sscEmployer "INSS Régimen Integral (empleador)" a.wages id (fun b => (inss (decide (50 ≤ (employeeCount? g i).getD 0))).amount b)
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := inssStatute) }
def inatec : PayrollTax := { name := "INATEC aporte mensual (2 %)", rateBp := 200 }

private def ministryPayroll (sectors : Option (List String)) : Bool :=
  (sectors.getD []).any fun sector => ["Ministerio de Educación", "MINED", "Ministerio de Salud", "MINSA"].contains sector

private def trainingCharge (base : Int) (event : String) (bearer : Bearer) : Charge :=
  charge .payroll inatec.name base id inatec.amount (event := event) (level := .central) (bearer := bearer)
    (statute := "Ley 582 arts. 34–36 (La Gaceta 72, 21 Apr 2022): 2 % of contributable employer wages; Treasury transfers and specified Ministry staff are subject to separate provisions.")

def inatecF : Family :=
  { name := "3000 INATEC 2 %", covers := [.payroll], run := fun _ facts _ =>
      if facts.entity == .company then
        if facts.company.payroll > 0 && ministryPayroll (companyEmployer facts).sectors then [] else
          [trainingCharge facts.company.payroll "payroll" .entity]
      else facts.household.adults.zipIdx.filterMap fun (adult, index) =>
        if adult.wages > 0 && !ministryPayroll (employerOf facts index).sectors then
          some (trainingCharge adult.wages s!"adult {index + 1}" .employer)
        else none }

def trainingNotes (facts : CanonGlobal) : List String :=
  let limit := "Ley 582 art. 36: INATEC is due on the remaining staff payroll; covered and excluded Ministry staff are not distinguished, so the amount is not computed."
  if facts.entity == .company then
    if facts.company.payroll > 0 && ministryPayroll (companyEmployer facts).sectors then [limit] else []
  else facts.household.adults.zipIdx.filterMap fun (adult, index) =>
    if adult.wages > 0 && ministryPayroll (employerOf facts index).sectors then some s!"adult {index + 1}: {limit}" else none

def families : List Family := [sscF, inatecF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := trainingNotes g ++ sizeNotes g ++ when (g.entity == .company) "INSS employer by head count (no head count: below 50)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inss true).amount 1000000 == 225000
#guard (inss false).amount 1000000 == 215000
#guard inatec.amount 1000000 == 20000

-- provenance: statute (Decreto 975 art. 11 (2) as reformed by Decreto 06-2019, copy law/decreto_06_2019_leybook22702.txt (not an
-- official site): employer 22.5 % from 50 workers, 21.5 % below; company payroll 1,234,567: 50 employees -> per-employee
-- 24,691 x 22.5 % = 5,555.475 -> 5,555 x 50 = 277,750; 49 employees -> 25,195 x 21.5 % = 5,416.9 -> 5,416 x 49 = 265,384;
-- household adult with employerEmployees 50: 1,234,567 x 22.5 % = 277,777.6 -> 277,777; 49: 7,654,321 x 21.5 % = 1,645,679.0)
#guard ((sscF.run [] (match Lean.Json.parse "{\"id\":\"c\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":0,\"payroll\":1234567,\"employees\":50}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [277750]
#guard ((sscF.run [] (match Lean.Json.parse "{\"id\":\"c\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":0,\"payroll\":1234567,\"employees\":49}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [265384]
#guard ((sscF.run [] (match Lean.Json.parse "{\"id\":\"h\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"household\",\"household\":{\"adults\":[{\"wages\":1234567,\"employerEmployees\":50.0},{\"wages\":7654321,\"employerEmployees\":49.0}]}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [277777, 1645679]

end NiGlobal.Social
