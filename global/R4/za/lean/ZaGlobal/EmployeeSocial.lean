import ZaGlobal.Social
import TaxKernel.Global2.MultiYear

/-!
# South Africa: employee UIF under the existing uniform employment profile

UIC Act 4 of 2002 s. 4(1)(a), (c), as amended by Act 45 of 2003 s. 208,
excludes both the employee and employer. Section 5(1) requires contributions
only from employees and employers to whom the Act applies. The shared `uifExempt`
predicate contains the supported 2025/2026 eligibility and validated hours.
Official wording, source versions and hashes

The existing top-level legal facts apply to every employee in the household.
They are passed to the year's PIT without changing remuneration, taxable income,
income tax or any employer-family calculation. No profile means no change.
-/

namespace ZaGlobal.EmployeeSocial
open TaxKernel TaxKernel.Global Lean

def factKeys : List String :=
  ["zaPublicServiceEmployment", "zaUifMonthlyHoursKnown", "zaUifMonthlyHours"]

/-- Pass the existing top-level facts to PIT. Nested facts cannot replace the
top-level employment profile that the employer families use. -/
def route (m : GlobalModel) (g : CanonGlobal) : Canon :=
  let c := m.route g
  if g.companyOnly then c else
  let raw := factKeys.foldl (fun raw key =>
    match g.raw.getObjVal? key with
    | .ok value => raw.setObjVal! key value
    | .error _ => match raw.getObjVal? key with
      | .ok _ => raw.setObjVal! key Json.null
      | .error _ => raw) c.raw
  { c with raw }

def pit (m : GlobalModel) (args : List String) (c : Canon) : Json :=
  let out := m.pit args c
  if ZaGlobal.uifExempt (CanonGlobal.ofCanon c) then
    out.setObjVal! "employeeSocial" (toJson (0 : Int))
  else out

def notes (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  let old := m.unsupported args g
  if g.companyOnly || !ZaGlobal.uifExempt g then old else
    old.map fun s => if s.startsWith "UIF/SDL final exemptions:" then
      "UIF/SDL uniform employment profile: the qualifying UIF exemption applies to employee and employer contributions (UIC Act ss. 4-5). SDL legal flags retain their stated conditions; mixed workers, changing hours and municipal exemptions are not represented."
    else s

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := route m, pit := pit m, unsupported := notes m }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end ZaGlobal.EmployeeSocial
