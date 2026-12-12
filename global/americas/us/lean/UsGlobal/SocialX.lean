import UsGlobal.Pit
import Compare.Extra
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# United States: employer payroll charges on the wages the optional adult inputs define (both years)

Tips (§ 3121 (q), § 3306 (s)) and overtime pay are wages for FICA, FUTA and California UI; salary-reduction HSA
contributions through a cafeteria plan are not (§ 3121 (a) (5) (G), § 3306 (b) (5) (G)); a minister's pay is not
FICA wages (§ 3121 (b) (8) (A)). A household whose adults carry none of these keys is unchanged (`adjust g = g`).
-/

namespace UsGlobal.SocialX
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def rawAdults (g : CanonGlobal) : List Json :=
  match g.household.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => a.toList
  | _ => []

def keys : List String := ["tips", "overtimePremium", "hsaSalaryReduction", "minister", "nonministerWages", "ministerHousingAfterRetirement", "ministerHousingAllowance",
  "restrictedStockVestedValue", "section83bGrantValue", "deferredCompNonqualifiedEntity", "optionSpreadRelatedTransfer",
  "employerPlanContributions"]

def touched (g : CanonGlobal) : Bool := (rawAdults g).any fun j =>
  let x := Compare.Extra.parseAdultX j
  Compare.Extra.hasAny j keys || Compare.Extra.employerPlanCorrectionInTrust x || x.employerPlanVestedNonexempt

-- IRC 3111(a)-(b),3121(a),(a)(5)(A),(b)(8)(A),402(b)(1),83(a):
-- plan qualification failure alone does not establish taxable vested pay.
def payWages (year : Nat) (a : Adult) (j : Json) (law : Nat := 0) : Int :=
  let x := Compare.Extra.parseAdultX j
  -- IRC 3121(b)(8)(A): ministry exclusion preserves the worker's covered job.
  -- IRC402(a),(b)(1),83(a),3111(a)-(b),3121(a): allocation funding
  -- alone establishes neither actual remuneration nor taxable vested rights
  -- in a nonexempt trust. Preserve declared salary and section83 income.
  -- Official2024Code402 SHA256eaca514317173d22ff550175c117634828dc4cd7b92a0615d7abfc552f6b77c6;
  -- 83 SHA256cecdf95d9db415339bb823e04e059c582b71211b19c5f92812b2d1fa85eb4cd6,
  -- read2026-11-28;the same prerequisites apply in2025 and2026.
  -- IRC3121(a),(b)(8)(A),(q): covered-job tips and overtime are employment remuneration.
  if x.minister then Compare.Extra.pos (Compare.Extra.ministerCoveredWages
    (a.wages + x.tips + x.overtimePremium) x
    - Compare.Extra.hsaExcludedSalary (Compare.Extra.yp year) a.age x) else
  a.wages + x.tips + x.overtimePremium - Compare.Extra.hsaExcludedSalary (Compare.Extra.yp year) a.age x
    + Compare.Extra.pos x.ministerHousingAllowance + Compare.Extra.section83Income x law
    + Compare.Extra.nonexemptEmployerPlan (Compare.Extra.yp year) a.wages a.selfEmployment x

-- Level: Federal (social) | Years in force: 2025 and 2026
-- Held law: exchange/law/US/us_usc2024_3111.html (USCODE-2024 Title 26, https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleC-chap21-subchapB-sec3111.htm, sha256=0c9979c8f3b95c9b642eac2dbebffce687aed3634e9bbef03ff49a059fb50757):
--   26 U.S.C. § 3111(a): "6.2 percent of the wages (as defined in section 3121(a)) paid by the employer with respect to employment"; § 3111(b): "1.45 percent of the wages (as defined in section 3121(a))".
-- Held law: exchange/law/US/us_usc2024_3121.html (https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleC-chap21-subchapC-sec3121.htm, sha256=17bef9602497afdf4c0792de0d89c81f417fee1a71e292f4e7dbc76d380903ab):
--   26 U.S.C. § 3121(a)(1): excludes remuneration after remuneration "equal to the contribution and benefit base (as determined under section 230 of the Social Security Act) with respect to employment has been paid to an individual by an employer during the calendar year" ($176,100 in 2025 per SSA 89 FR 85276; $184,500 in 2026 per SSA FR 2025-19763 / IRS Topic 751; FUTA $7,000 per 26 U.S.C. § 3306(b)(1)).
-- Conditions: per-individual employer remuneration ceiling [modelled via employeeWages list or worker count]; multi-employer successor tacking under § 3121(a)(1) [not modelled]; minister exclusion § 3121(b)(8)(A) [input flag minister].
def jsonWage (v : Json) : Option Int :=
  match v with
  | .num n =>
    let d : Int := (10 : Int) ^ n.exponent
    some (Compare.Extra.pos ((2 * n.mantissa + d) / (2 * d)))
  | .obj _ =>
    let x := Compare.Extra.gi v "wages" (Compare.Extra.gi v "amount" (-1))
    if x ≥ 0 then some x else none
  | _ => none

def coEmpWages (g : CanonGlobal) : List Int :=
  let cj := g.raw.getObjValD TaxKernel.K.«company».name
  let a := TaxKernel.K.«employeeWages».arr cj
  let arr := if a.isEmpty then TaxKernel.K.«employeeWages».arr g.raw else a
  arr.toList.filterMap jsonWage

/-- 26 U.S.C. §§ 3111(a)-(b), 3121(a)(1), 3306(b)(1); Cal. UIC § 930: per-employee wage ceilings use explicit worker list or worker count when `employees` is 0. -/
def coEmpCount (g : CanonGlobal) : Nat :=
  if g.company.employees > 0 then g.company.employees else
  let ws := coEmpWages g
  if !ws.isEmpty then ws.length else
  let cj := g.raw.getObjValD TaxKernel.K.«company».name
  let n := Compare.Extra.gi cj "employeeCount"
    (Compare.Extra.gi cj "headcount"
    (Compare.Extra.gi cj "workerCount"
    (Compare.Extra.gi g.raw "employees"
    (Compare.Extra.gi g.raw "employeeCount"
    (Compare.Extra.gi g.raw "headcount"
    (Compare.Extra.gi g.raw "workerCount" 0))))))
  if n > 0 then n.toNat else 0

def adjust (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company then
    let ws := coEmpWages g
    let wsSum := ws.foldl (· + ·) 0
    let n := coEmpCount g
    let emp := if g.company.employees > 0 then g.company.employees else n
    let pay := if g.company.payroll > 0 then g.company.payroll else wsSum
    if emp != g.company.employees || pay != g.company.payroll then
      { g with company := { g.company with employees := emp, payroll := pay } }
    else g
  else if !touched g then g else
  let ads := (g.household.adults.zip (rawAdults g)).map fun (a, j) => { a with wages := payWages g.year a j (Compare.Extra.lawYear g.household.raw) }
  { g with household := { g.household with adults := ads } }

def addCharge (a b : Charge) : Charge :=
  { a with base := a.base + b.base, relieved := a.relieved + b.relieved,
           gross := a.gross + b.gross, credit := a.credit + b.credit, due := a.due + b.due }

def sumChargeLists : List (List Charge) → List Charge
  | [] => []
  | [cs] => cs
  | cs :: rest => List.zipWith addCharge cs (sumChargeLists rest)

def wrap (f : Family) : Family :=
  { f with run := fun args g x =>
      let g1 := adjust g
      if g1.entity == .company then
        let ws := coEmpWages g1
        let wsSum := ws.foldl (· + ·) 0
        if !ws.isEmpty && (g.company.payroll == 0 || wsSum == g1.company.payroll) then
          sumChargeLists (ws.map fun w => f.run args { g1 with company := { g1.company with payroll := w, employees := 1 } } x)
        else
          f.run args g1 x
      else
        f.run args g1 x }

end UsGlobal.SocialX
