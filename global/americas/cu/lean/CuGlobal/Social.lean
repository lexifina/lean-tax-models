import CuGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Cuba 2025 and 2026: Contribución a la Seguridad Social (2200), Impuesto por la Utilización de la Fuerza de Trabajo (3000)

Source: Ley 174 (2025 budget, GOC-2024-O127, 30/12/2024) with Ley 113.
* **art. 19.1**: "Se establece, para el ejercicio fiscal 2025, el catorce por ciento (14 %) como tipo impositivo de la
  Contribución a la Seguridad Social, exigible a las entidades y a los actores económicos no estatales … que empleen a
  los beneficiarios del régimen general" (base: Ley 113 art. 289, the wages paid).
* **art. 91**: "Se establece para el Impuesto por la Utilización de la Fuerza de Trabajo el cinco por ciento (5 %)
  como tipo impositivo para el año 2025" (Ley 113 art. 228: base the wages paid); art. 92 exempts agricultural
  listed employers for directly hired agricultural-production staff (juridical classes below).
* **2026, Ley181 art19.1**: "catorce por ciento (14 %)" for general-regime employers; art19.3 excepts differentiated regimes. **art75**: "cinco por ciento (5 %) ... salvo las excepciones"; art76 lists direct agricultural-production exemptions. These annual provisions were read independently; evidence and conditions in owners/CU/EMPLOYER_CORPORATE_EVIDENCE_REVIEW.md.
-/

namespace CuGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon CuGlobal

def css : Contribution := { name := "Contribución a la Seguridad Social", sched := Schedule.flat 1400 }

-- provenance: property (well-formedness of the parameter record)
theorem css_valid : TaxKernel.Contribution.wf css = true := by decide
def fuerza : PayrollTax := { name := "Impuesto por la Utilización de la Fuerza de Trabajo", rateBp := 500 }
def ordinarySscF : Family :=
  let f := employerFamily "2200 Contribución a la Seguridad Social" [css] "Ley 174 (2025) art. 19.1 (14 %); Ley 113 art. 289"
  { f with run := fun args g cs => (f.run args g cs).map fun ch =>
      { ch with statute := if g.year == 2026 then "Ley181 (2026) art19.1-3: general-regime employer contribution14%; Ley113 art289" else ch.statute } }

/-- Ley113 art289: "la totalidad de los salarios devengados". Both Ley174
art19.1 (2025) and Ley181art19.1 (2026): "catorce por ciento (14 %)".
Company aggregate payroll is rounded once, independently of headcount. -/
def sscF : Family :=
  { ordinarySscF with run := fun args g cs =>
    if g.entity != .company then ordinarySscF.run args g cs
    else [charge .sscEmployer css.name g.company.payroll id css.amount
      (event := "payroll") (level := .social) (bearer := .entity)
      (statute := "Ley113 arts286-290: general-regime aggregate remuneration; " ++
        (if g.year == 2026 then "Ley181 (2026) art19.1-2: 14% total contribution"
         else "Ley174 (2025) art19.1-2: 14% total contribution"))] }

/-- Ley113 art230(f): "las remuneraciones a los trabajadores discapacitados"
are excluded from workforce-utilization tax only. 2025 Ley174art91 and 2026
Ley181art75 each publish "cinco por ciento (5 %)". The supplied amount is
included in company.payroll; it is not a percentage, credit, or status flag.
Source conditions and both-year evidence: owners/CU/FIXES.md CU-05. -/
def disabledPayroll (g : CanonGlobal) : Int :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => TaxKernel.K.«cuDisabledWorkerPayroll».int j
  | _ => 0

def invalidDisabledPayroll (g : CanonGlobal) : Bool :=
  disabledPayroll g < 0 || disabledPayroll g > pos g.company.payroll

def disabledPayrollUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .company && invalidDisabledPayroll g)
    "3000: disabled-worker remuneration must be nonnegative and included in total company payroll; tax not computed"

/-- 2025 Ley174art92 and 2026 Ley181art76: "cooperativas, unidades básicas
 de producción cooperativa, empresas estatales ... personal contratado directamente
 a la producción agropecuaria". This supplied subset excludes remuneration already
 in cuDisabledWorkerPayroll, preventing duplicate base exclusions. -/
def agriculturalPayroll (g : CanonGlobal) : Int :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => TaxKernel.K.«cuAgriculturalPayrollOutsideDisabled».int j
  | _ => 0

def agriculturalPayrollIssue (g : CanonGlobal) : Option String :=
  let a := agriculturalPayroll g
  let d := disabledPayroll g
  let j := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  if a < 0 then some "direct agricultural-production payroll subset is negative"
  else if a == 0 then none
  else if !(["cooperative", "basicCooperativeProductionUnit", "stateEnterprise"].contains (TaxKernel.K.«cuAgriculturalEmployerClass».str j)) then
    some "employer class outside supported agricultural-production exemption classes"
  else if a + pos d > pos g.company.payroll then
    some "agricultural payroll outside disabled-worker payroll exceeds remaining total payroll"
  else none

def agriculturalPayrollUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then []
  else match agriculturalPayrollIssue g with
    | none => []
    | some why => ["3000: " ++ why ++ "; tax not computed"]

def workforceUnsupported (g : CanonGlobal) : List String :=
  disabledPayrollUnsupported g ++ agriculturalPayrollUnsupported g

def ordinaryPayF : Family :=
  let f := payrollFamily "3000 Impuesto por la Utilización de la Fuerza de Trabajo" fuerza "Ley 174 (2025) art. 91 (5 %); Ley 113 art. 228"
  { f with run := fun args g cs => (f.run args g cs).map fun ch =>
      { ch with statute := if g.year == 2026 then "Ley181 (2026) art75: general workforce tax5%, statutory exceptions apply; Ley113 art228" else ch.statute } }

def payF : Family :=
  { ordinaryPayF with run := fun args g cs =>
    if g.entity != .company then ordinaryPayF.run args g cs
    else if invalidDisabledPayroll g || (agriculturalPayrollIssue g).isSome then []
    else if agriculturalPayroll g > 0 then
      [charge .payroll fuerza.name g.company.payroll
        (fun b => pos (b - disabledPayroll g - agriculturalPayroll g)) fuerza.amount (event := "payroll")
        (statute := "Ley113 arts228-230(f); direct agricultural-production remuneration outside disabled-worker subset; " ++
          (if g.year == 2026 then "Ley181 (2026) arts75-76: 5% and specified employer exemption"
           else "Ley174 (2025) arts91-92: 5% and specified employer exemption"))]
    else if disabledPayroll g == 0 then ordinaryPayF.run args g cs
    else [charge .payroll fuerza.name g.company.payroll
      (fun b => pos (b - disabledPayroll g)) fuerza.amount (event := "payroll")
      (statute := "Ley113 arts228-230(f): excluded disabled-worker remuneration; " ++
        (if g.year == 2026 then "Ley181 (2026) art75: 5%" else "Ley174 (2025) art91: 5%"))] }

def families : List Family := [sscF, payF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  workforceUnsupported g
  ++ when (g.household.adults.any (·.wages > 0)) "employers with a differentiated regime (Ley 174 art. 19.3, Ley 118, Mariel) and the art. 92 exemptions not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard css.amount 100000 == 14000
#guard fuerza.amount 100000 == 5000

end CuGlobal.Social
