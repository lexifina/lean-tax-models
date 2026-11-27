import UsGlobal.Pit
import Compare.Extra

/-!
# United States: employer payroll charges on the wages the optional adult inputs define (both years)

Tips (§ 3121 (q), § 3306 (s)) and overtime pay are wages for FICA, FUTA and California UI; salary-reduction HSA
contributions through a cafeteria plan are not (§ 3121 (a) (5) (G), § 3306 (b) (5) (G)); a minister's pay is not
FICA wages (§ 3121 (b) (8) (A)). A household whose adults carry none of these keys is unchanged (`adjust g = g`).
-/

namespace UsGlobal.SocialX
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def rawAdults (g : CanonGlobal) : List Json :=
  match g.household.raw.getObjVal? "adults" with
  | .ok (.arr a) => a.toList
  | _ => []

def keys : List String := ["tips", "overtimePremium", "hsaSalaryReduction", "minister", "nonministerWages", "ministerHousingAfterRetirement", "ministerHousingAllowance",
  "restrictedStockVestedValue", "section83bGrantValue", "deferredCompNonqualifiedEntity", "optionSpreadRelatedTransfer",
  "employerPlanContributions"]

def touched (g : CanonGlobal) : Bool := (rawAdults g).any fun j => Compare.Extra.hasAny j keys

-- 26 U.S.C. §§ 3111(a)-(b), 3121(a),(a)(5)(A),(b)(8)(A), 415(c)(1)(B), 402(b)(1): non-minister cash housing allowance and uncompensated nonexempt plan allocations are covered employment wages
def payWages (year : Nat) (a : Adult) (j : Json) (law : Nat := 0) : Int :=
  let x := Compare.Extra.parseAdultX j
  -- IRC 3121(b)(8)(A): ministry exclusion does not remove the same covered job.
  if x.minister then Compare.Extra.pos (Compare.Extra.ministerCoveredWages a.wages x
    - Compare.Extra.hsaExcludedSalary (Compare.Extra.yp year) a.age x) else
  let se := a.selfEmployment + x.guaranteedPayments + (if x.limitedPartner then 0 else x.partnershipShare)
  -- 26 CFR § 1.415(c)-2(c)(2): unpaid nonqualified deferred compensation (§ 457A) is excluded from § 415(c)(3) compensation
  let s83 := Compare.Extra.section83Income x law - (if Compare.Extra.preLaw law 2009 then 0 else Compare.Extra.pos x.deferredCompNonqualifiedEntity)
  let comp := a.wages + x.tips + x.overtimePremium + Compare.Extra.pos x.ministerHousingAllowance + s83 + se
  let nonex := if x.employerPlanContributions > 0 && comp ≤ 0 then Compare.Extra.pos x.employerPlanContributions else 0
  a.wages + x.tips + x.overtimePremium - Compare.Extra.hsaExcludedSalary (Compare.Extra.yp year) a.age x
    + Compare.Extra.pos x.ministerHousingAllowance + Compare.Extra.section83Income x law + nonex

/-- 26 U.S.C. §§ 3111(a), 3121(a)(1), 3306(b)(1); Cal. UIC § 930: per-employee wage ceilings use explicit worker count when `employees` is 0. -/
def coEmpCount (g : CanonGlobal) : Nat :=
  if g.company.employees > 0 then g.company.employees else
  let cj := g.raw.getObjValD "company"
  let ws := (arrField cj "employeeWages").size
  if ws > 0 then ws else
  let n := Compare.Extra.gi cj "employeeCount" (Compare.Extra.gi cj "headcount" (Compare.Extra.gi cj "workerCount" 0))
  if n > 0 then n.toNat else 0

def adjust (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company then
    let n := coEmpCount g
    if n > 0 && g.company.employees == 0 then { g with company := { g.company with employees := n } } else g
  else if !touched g then g else
  let ads := (g.household.adults.zip (rawAdults g)).map fun (a, j) => { a with wages := payWages g.year a j (Compare.Extra.lawYear g.household.raw) }
  { g with household := { g.household with adults := ads } }

def wrap (f : Family) : Family := { f with run := fun args g x => f.run args (adjust g) x }

end UsGlobal.SocialX
