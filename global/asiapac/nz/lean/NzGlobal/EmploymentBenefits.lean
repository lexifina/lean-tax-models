import NzGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NzGlobal.EmploymentBenefits
open TaxKernel TaxKernel.Global Lean
open NzGlobal.HouseholdConcepts

/- Income Tax Act 2007 CE 1,CE 5,MB 1: employment benefits enter the income used to assess family benefits. -/
def withIncome (rs : List NzGlobal.HouseholdConcepts.Rule) (c : HouseholdLine) : HouseholdLine :=
  let h := rs.foldl (fun h r =>
    if r.who != .adult || !(r.acts.any (fun a => match a with | .add k _ => k == TaxKernel.K.«wages» | _ => false)) then h else
    ((TaxKernel.K.«adults».arr c.raw).toList).zipIdx.foldl (fun h (p, i) =>
      if has p r.key.name then mapIdx h "adults" i (fun a => TaxKernel.K.«wages».addInt a (r.taxable p c.raw)) else h) h) c.raw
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
      j.setObjVal! TaxKernel.K.«benefits».name (toJson (TaxKernel.K.«benefits».int (m.pit args c'))) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end NzGlobal.EmploymentBenefits

-- provenance: property (L057 reviewer D14: the typed key test agrees with the name test it replaced on every rule of the lists the code runs on)
#guard (NzGlobal.HouseholdConcepts.rules25 ++ NzGlobal.HouseholdConcepts.rules26).all fun r => r.acts.all fun a => match a with | .add k _ => (k == TaxKernel.K.«wages») == (k.name == "wages") | _ => true
