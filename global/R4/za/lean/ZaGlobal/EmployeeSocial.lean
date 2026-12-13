import ZaGlobal.Social
import ZaTax.Basic
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys

/-!
# South Africa: employee UIF under the employment profile

UIC Act 4 of 2002 s. 4(1)(a), (c), as amended by Act 45 of 2003 s. 208,
excludes both the employee and employer. Section 5(1) requires contributions
only from employees and employers to whom the Act applies. The shared `uifAdultExempt`
predicate contains the supported 2025/2026 eligibility and validated hours.
Official wording, source versions and hashes: global/owners/ZA/SOCIAL_LAW.md.

Common facts are passed to the year's PIT; an adult can supply their own monthly hours.
This does not change remuneration, taxable income or income tax. No profile means no change.
-/

namespace ZaGlobal.EmployeeSocial
open TaxKernel TaxKernel.Global Lean

def factKeys : List String :=
  ["zaPublicServiceEmployment", "zaUifMonthlyHoursKnown", "zaUifMonthlyHours"]

/-- Pass the existing top-level facts to PIT. Nested facts cannot replace the
top-level employment profile that the employer families use. -/
def route (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if g.companyOnly then c else
  let raw := factKeys.foldl (fun raw key =>
    match g.raw.getObjVal? key with
    | .ok value => raw.setObjVal! key value
    | .error _ => match raw.getObjVal? key with
      | .ok _ => raw.setObjVal! key Json.null
      | .error _ => raw) c.raw
  { c with raw }

def pit (m : GlobalModel) (args : List String) (c : HouseholdLine) : Json :=
  let out := m.pit args c
  let g := CanonGlobal.ofCanon c
  let exempt := c.adults.zipIdx.foldl (fun total (worker, idx) =>
    if ZaGlobal.uifAdultExempt g idx then total + ZaTax.uif.amount worker.wages else total) 0
  if exempt == 0 then out else
    let amount := (out.getObjValAs? Int "employeeSocial").toOption.getD 0
    out.setObjVal! TaxKernel.K.«employeeSocial».name (toJson (pos (amount - exempt)))

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := route m, pit := pit m }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end ZaGlobal.EmployeeSocial
