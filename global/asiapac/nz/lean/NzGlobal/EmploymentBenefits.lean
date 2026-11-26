import NzGlobal.HouseholdConcepts

namespace NzGlobal.EmploymentBenefits
open TaxKernel TaxKernel.Global Lean
open NzGlobal.HouseholdConcepts

/- Income Tax Act 2007 CE 1,CE 5,MB 1: employment benefits enter the income used to assess family benefits. -/
def withIncome (rs : List NzGlobal.HouseholdConcepts.Rule) (c : Canon) : Canon :=
  let h := rs.foldl (fun h r =>
    if r.who != .adult || !(r.acts.any (fun a => match a with | .add "wages" _ => true | _ => false)) then h else
    (arr c.raw "adults").zipIdx.foldl (fun h (p, i) =>
      if has p r.key then mapIdx h "adults" i (fun a => addI a "wages" (r.taxable p c.raw)) else h) h) c.raw
  if h == c.raw then c else
  match parseCanon h with
  | .ok c' => { c' with id := c.id, year := c.year }
  | .error _ => c

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c =>
      let j := m.pit args c
      let rs := if c.year ≥ 2026 then rules26 else rules25
      let c' := withIncome rs c
      if c'.raw == c.raw then j else
      j.setObjVal! "benefits" (toJson (intField (m.pit args c') "benefits")) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end NzGlobal.EmploymentBenefits
