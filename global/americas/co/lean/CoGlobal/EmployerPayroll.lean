import CoGlobal.Y2026.Social
import CoGlobal.EmployeeContributions
import TaxKernel.Keys
import TaxKernel.KeyRead
import CoGlobal.FamilyIds
import CoGlobal.ChargeIds

/-! # Declared ordinary employer payroll, 2025 and 2026
ET114-1: eligible declaring employers, each worker earning "menos de diez (10)
salarios mínimos mensuales legales vigentes"; par1 "diez ... o más" remains liable.
Law21/1982 art12(2): SENA "dos por ciento (2%)"; Law89/1988 art1:
ICBF "tres por ciento (3%) ... nómina mensual de salarios"; Law21 art17 base.
Both current-year minimum wages and official original URLs/version/hashes/words
are read in owners/CO/FIXES.md candidate10 and SOURCES.json. No indexed figure
is carried from 2025 to 2026. The ordinary family uses the current-year threshold;
this wrapper handles explicitly confirmed employer and individual worker inputs.

coEmployerOrdinaryExoneratedScopeConfirmed affirms ordinary private declaring
income-tax employer, fully eligible under ET114-1, complete ordinary nonintegral
salary base in twelve equal full-month periods. Company workers have uniform
annual remuneration unless company.coEmployerOrdinaryEmployeeAnnualWages lists
each worker's ordinary annual remuneration. The list must match both the employee
count and total payroll. Without the list payroll divided by employees must be exact. Household
worker employer facts apply to every represented wage earner. Special employers,
noneligible employers, other payroll components, nonuniform periods and
payment rounding need other facts. Missing/false retains the legacy profile.
Caja, pension and ARL remain untouched; above the current-year limit
ordinary SENA/ICBF stay ON. No employer eligibility is inferred from entity kind.
Registry record access: household flag or company flag takes precedence
over legacy root when present, including false; legal scope is unchanged.
See owners/CO/FIXES.md candidate11.
-/
namespace CoGlobal.EmployerPayroll
open TaxKernel TaxKernel.Global Lean

/-- Present record flag, including false, precedes legacy root; absence is compatible. -/
def confirmed (g : CanonGlobal) : Bool :=
  let recordJ := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else g.household.raw
  if (recordJ.getObjVal? TaxKernel.K.«coEmployerOrdinaryExoneratedScopeConfirmed».name).toOption.isSome then
    TaxKernel.K.«coEmployerOrdinaryExoneratedScopeConfirmed».bool recordJ
  else TaxKernel.K.«coEmployerOrdinaryExoneratedScopeConfirmed».bool g.raw

def selected (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    confirmed g

private def ordinarySenaIcbf (salary : Int) : Int := divR .down (500 * salary) BP

def workerDue (year : Nat) (w : Int) : Int :=
  if w < 12 * 10 * EmployeeContributions.minimumWage year then 0
  else ordinarySenaIcbf w

def companyWageInput (g : CanonGlobal) : Option Json :=
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  (company.getObjVal? TaxKernel.K.«coEmployerOrdinaryEmployeeAnnualWages».name).toOption

def validatedCompanyWages (g : CanonGlobal) (detail : Json) : Option (List Int) :=
  match detail.getArr?.bind (fun records => records.toList.mapM Json.getInt?) with
  | .error _ => none
  | .ok wages =>
    if wages.length == g.company.employees && wages.all (fun wage => wage >= 0) &&
        wages.sum == g.company.payroll then some wages else none

/-- ET art. 114-1 and par. 1: assess the threshold per worker, not on mean pay. -/
def companyDue (g : CanonGlobal) : Option Int :=
  match companyWageInput g with
  | some detail => (validatedCompanyWages g detail).map fun wages => (wages.map (workerDue g.year)).sum
  | none =>
    let employees : Int := g.company.employees
    let payroll := g.company.payroll
    if payroll == 0 then some 0 else
    if payroll > 0 && employees > 0 && payroll % employees == 0 then
      some (employees * workerDue g.year (payroll / employees))
    else none

def known (g : CanonGlobal) : Bool :=
  if g.entity == .company then (companyDue g).isSome else
    g.household.adults.all (fun a => a.wages >= 0)

def family (f : Family) : Family :=
  { f with run := fun args g ts =>
      let old := f.run args g ts
      if !selected g then old else
      let companyAmount := if g.entity == .company then companyDue g else some 0
      if companyAmount.isNone || (g.entity != .company && !known g) then
        old.filter (fun c => !c.isId CoGlobal.ChargeIds.SENA2AndIcbf3) else
      old.map fun c =>
        if !c.isId CoGlobal.ChargeIds.SENA2AndIcbf3 then c else
        let amount := if g.entity == .company then companyAmount.getD 0 else workerDue g.year c.base
        let statute := "ET114-1/par1; Law21/1982 arts12(2)/17; Law89/1988 art1/par1; confirmed ordinary eligible employer with twelve equal salary periods, SENA2%+ICBF3% only at/above10current-yearSMMLV; no base floor/cap; official sources/conditions owners/CO/FIXES.md"
        { c with gross := amount, credit := 0, due := amount, statute } }

def notes (g : CanonGlobal) : List String :=
  if !selected g then [] else
  if !known g then
    ["3000 SENA/ICBF uncomputed: supplied company worker wages must be nonnegative integers matching employee count and aggregate payroll. Without worker wages, company payroll must have exact uniform per-worker division unless zero. Caja retains prior behaviour."]
  else
    ["Employer payroll: declared ordinary private ET114-1 eligible income-tax employer, complete ordinary salary base in twelve equal full months; ten-current-year-SMMLV threshold applies to each supplied worker wage, or to the confirmed uniform worker wage. Special/noneligible employers and actual qualification/payment rounding are not inferred."]

/-- ET art. 114-1 and Ley 100 art. 204: substitute only the health component
after the company pension and ARL routes have selected their assessment. -/
def adjustCompanyHealth (g : CanonGlobal) (assessments : List Charge) : List Charge :=
  if g.entity != .company || !selected g then assessments else
  match (companyWageInput g).bind (validatedCompanyWages g) with
  | none => assessments
  | some wages =>
    let health := if g.year == 2026 then Y2026.Social.healthEmp26 else Social.healthEmp
    let adjustment := (wages.map health).sum - AmerCommon.payrollAmount health g.company
    assessments.map fun assessment =>
      if !assessment.isId CoGlobal.ChargeIds.PensionAndHealthEmployer then assessment else
      let statute := assessment.statute ++ "; ET art. 114-1: health assessed on supplied worker wages"
      { assessment with gross := assessment.gross + adjustment, due := assessment.due + adjustment, statute }

def companyHealthNotes (g : CanonGlobal) : List String :=
  if g.entity != .company || !selected g then [] else
  match companyWageInput g with
  | none => []
  | some detail =>
    if (validatedCompanyWages g detail).isSome then
      ["Employer health (ET art. 114-1) uses the supplied individual wages. Pension and ARL retain their prior calculation."]
    else ["Employer health: supplied individual wages did not reconcile; combined employer pension/health retains its prior aggregate estimate."]

/-- Ley 100 art. 17, as amended by Ley 797 art. 4. The adult flag confirms
ordinary old-age pension eligibility throughout all reported wage periods and
that no voluntary employer pension contribution is included. -/
def oldAgePensionerEvents (g : CanonGlobal) : List String :=
  if g.entity == .company || (g.year != 2025 && g.year != 2026) then [] else
  let rawAdults := (g.household.raw.getObjValAs? (Array Json) "adults").toOption.getD #[]
  g.household.adults.zipIdx.filterMap fun (adult, index) =>
    let record := (rawAdults[index]?).getD Json.null
    let confirmed := (record.getObjValAs? Bool "coEmployerOldAgePensionCessationConfirmed").toOption.getD false
    if adult.wages > 0 && adult.pension > 0 && confirmed then some s!"adult {index + 1}" else none

/-- Private, ordinary, nonintegral pay in twelve equal full months from one
ET 114-1 eligible employer. Cash wages and the additional vested allocation
are the complete remuneration; the allocation is not already in wages.
`salary` confirms direct consideration (CST 127); `nonSalary` confirms a
qualifying expressly agreed benefit (CST 128), not disguised direct pay.
In a mixed ten-SMMLV case the ET 114-1 exemption is a separate worker fact. -/
private structure AllocationBase where
  annualIBC : Int
  payrollSalary : Int
  exempt114 : Option Bool

private def allocationBases (g : CanonGlobal) : List (String × AllocationBase) :=
  if g.entity == .company || (g.year != 2025 && g.year != 2026) then [] else
  let adults := TaxKernel.K.«adults».arr g.household.raw
  g.household.adults.zipIdx.filterMap fun (adult, index) => do
    let record ← adults[index]?
    let (payment, treatment) ← Social.classifiedEmployerAllocation record
    guard (adult.pension == 0 && Social.hasPayrollEvent g adult index)
    let total := adult.wages + payment
    let salary := if treatment == "salary" then total else adult.wages
    -- Ley 1393/2010 art. 30: «no podrán ser superiores al 40% del total de la remuneración».
    let covered := max salary (total * (100 - 40) / 100)
    let annualIBC := 12 * (if g.year == 2026 then Y2026.Social.ibc26 covered else Social.ibc covered)
    let cutoff := 12 * 10 * EmployeeContributions.minimumWage g.year
    let exempt114 := if salary >= cutoff then some false else if total < cutoff then some true
      else (record.getObjValAs? Bool "coEmployerHealthExemptForWorker").toOption
    return (s!"adult {index + 1}", { annualIBC, payrollSalary := salary, exempt114 })

private def allocationCharge (year : Nat) (basis : AllocationBase) (assessment : Charge) : Option Charge := do
  if assessment.isId CoGlobal.ChargeIds.CajaDeCompensacionFamiliar4 || assessment.isId CoGlobal.ChargeIds.SENA2AndIcbf3 then
    let salary := basis.payrollSalary -- Ley 21/1982 art. 17: «la totalidad de los pagos ... integrantes del salario».
    let amount ← if assessment.isId CoGlobal.ChargeIds.CajaDeCompensacionFamiliar4 then some (Social.cajaEmp salary)
      else basis.exempt114.map (fun exempt => if exempt then 0 else ordinarySenaIcbf salary)
    let statute := assessment.statute ++ "; CST arts. 127–128; Ley 21/1982 arts. 12, 17; Ley 89/1988 art. 1; ET art. 114-1 (worker salary payroll, without the social insurance floor or cap)"
    return { assessment with base := salary, gross := amount, credit := 0, due := amount, statute }
  if !(assessment.isId CoGlobal.ChargeIds.PensionContributionEmployer || assessment.isId CoGlobal.ChargeIds.HealthContributionEmployer || assessment.isId CoGlobal.ChargeIds.ARLPremiumEmployerClassI) then
    return assessment
  let base := basis.annualIBC
  let healthDue := divR .down (850 * base) BP -- Ley 100 art. 204: «a cargo del empleador será del 8.5%».
  let amount ← if assessment.isId CoGlobal.ChargeIds.HealthContributionEmployer then
      basis.exempt114.map (fun exempt => if exempt then 0 else healthDue)
    else if assessment.isId CoGlobal.ChargeIds.PensionContributionEmployer then
      some (if year == 2026 then Y2026.Social.pensionEmp26 base else Social.pensionEmp base)
    else some (if year == 2026 then Y2026.Social.arlEmp26 base else Social.arlEmp base)
  let statute := assessment.statute ++ "; CST arts. 127–128; Ley 1393/2010 art. 30; Decreto 1295/1994 art. 17; annualised monthly contribution base"
  return { assessment with base, gross := amount, due := amount, statute }

private def workerFamily (f : Family) : Family :=
  { f with run := fun args g ts =>
      if (f.id == some CoGlobal.FamilyIds.fam3000AportesParafiscalesCajaSenaIcbf) && g.entity != .household then f.run args g ts else
      let events := oldAgePensionerEvents g
      let allocations := allocationBases g
      (f.run args g ts).filterMap fun assessment =>
        if assessment.isId CoGlobal.ChargeIds.PensionContributionEmployer && events.contains assessment.event then
          let statute := "Ley 100 de 1993 art. 17; Ley 797 de 2003 art. 4 (cessation of mandatory employer pension)"
          some { assessment with gross := 0, credit := 0, due := 0, statute }
        else match allocations.lookup assessment.event with
          | some basis => allocationCharge g.year basis assessment
          | none => some assessment }

def wrap (m : GlobalModel) : GlobalModel :=
  let families := m.families.map fun f =>
    if (f.id == some CoGlobal.FamilyIds.fam3000AportesParafiscalesCajaSenaIcbf) then workerFamily (family f) else
    if (f.id == some CoGlobal.FamilyIds.fam2200EmployerPensionAndHealthContribut) then workerFamily f else f
  let unsupported := fun args g => Id.run do
    let allocations := allocationBases g
    return m.unsupported args g ++ notes g ++
    (allocations.filterMap fun (event, basis) => if basis.exempt114.isSome then none else
      some (event ++ ": employer health uncomputed: confirm ET art. 114-1 exemption for the worker; SENA/ICBF is also undetermined. The pension IBC is not the exemption threshold.")) ++
    (if g.entity == .company then [] else (TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx.filterMap fun (record, index) =>
      if TaxKernel.K.«employerPensionContribution».int record > 0 && (allocations.lookup s!"adult {index + 1}").isNone then
        some (s!"adult {index + 1}: employer contribution base uses wages only; private pension allocation requires confirmed ordinary salary or qualifying nonsalary treatment (CST arts. 127–128; Ley 1393/2010 art. 30).")
      else none) ++
    (if (oldAgePensionerEvents g).isEmpty then [] else
      ["Ley 100 art. 17: mandatory employer pension ceased for the confirmed old-age pensioner. Employee contributions, voluntary pension payments and aggregate company payroll are outside this profile."])
  { m with families, unsupported }

end CoGlobal.EmployerPayroll
