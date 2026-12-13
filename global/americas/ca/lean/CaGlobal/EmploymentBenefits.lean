import CaGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace CaGlobal.EmploymentBenefits
open TaxKernel TaxKernel.Global Lean
open CaGlobal.HouseholdConcepts

/- ITA ss.6(1)(a),122.5,122.6: employment benefits enter the income used to assess family benefits. -/
def withIncome (rs : List CaGlobal.HouseholdConcepts.Rule) (c : HouseholdLine) : HouseholdLine :=
  let h := rs.foldl (fun h r =>
    -- ITA ss. 6(1)(e), 6(2), 122.5(1),(3), 2025/2026: the assessed standby charge is
    -- employment income included in “the individual’s income for the taxation year”.
    -- Ontario Taxation Act, 2007 s. 103.8(3): the credit uses “adjusted income”.
    -- The s. 6(2) amount is computed by the concept rule; it remains noncash for EI.
    let field := if r.acts.any (fun a => match a with | .add k _ => k == TaxKernel.K.«wages» | _ => false) then "wages"
      else if r.acts.any (fun a => match a with | .add k _ => k == TaxKernel.K.«companyCarStandbyBenefit» | _ => false)
      then "companyCarStandbyBenefit" else ""
    if r.who != .adult || field == "" then h else
    ((TaxKernel.K.«adults».arr c.raw).toList).zipIdx.foldl (fun h (p, i) =>
      if has p r.key.name then mapIdx h "adults" i (fun a => addI a field (r.taxable p c.raw)) else h) h) c.raw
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
end CaGlobal.EmploymentBenefits

-- provenance: property (L057 reviewer D14: the typed key test agrees with the name test it replaced on every rule of the lists the code runs on)
#guard (CaGlobal.HouseholdConcepts.rules25 ++ CaGlobal.HouseholdConcepts.rules26).all fun r => r.acts.all fun a => match a with | .add k _ => (k == TaxKernel.K.«wages») == (k.name == "wages") && (k == TaxKernel.K.«companyCarStandbyBenefit») == (k.name == "companyCarStandbyBenefit") | _ => true
