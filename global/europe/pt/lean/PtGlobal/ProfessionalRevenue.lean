import PtGlobal.HouseholdConcepts

/-!
# Professional revenue in the simplified IRS regime, 2025 and 2026

CIRS art. 31(1)(b): "0,75 aos rendimentos das atividades profissionais
especificamente previstas na tabela a que se refere o artigo 151.º".
The native selfEmployment input denotes gross professional receipts and its
personCalc already applies this coefficient. Pass the professional gross amount
through that input once. CIRS art. 28 supplies the existing regime selection.
Sources, versions, hashes and conditions

This correction selects IRS charges only. Contribution outputs retain their
existing calculation pending the separate contribution-law reading. Other
business classes, accounting treatment and the original concept rules are
preserved. No new input or eligibility confirmation is introduced.
-/
namespace PtGlobal.ProfessionalRevenue
open Lean TaxKernel TaxKernel.Global

def professional (a : Json) : Bool :=
  HouseholdConcepts.ptSimpl a && HouseholdConcepts.str a "businessActivity" == "profession"

def active (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
  (HouseholdConcepts.arr g.household.raw "adults").any fun a =>
    professional a && HouseholdConcepts.num a "businessRevenue" > 0

def corrected (rs : List HouseholdConcepts.Rule) : List HouseholdConcepts.Rule :=
  rs.map fun r => if r.key != "businessRevenue" then r else
    { r with taxable := fun a h =>
        if professional a then pos (HouseholdConcepts.num a "businessRevenue") else r.taxable a h }

def family (m : GlobalModel) (rs : List HouseholdConcepts.Rule) (ds : List HouseholdConcepts.DispRule) : Family :=
  let original := HouseholdConcepts.family m rs ds
  let revised := HouseholdConcepts.family m (corrected rs) ds
  { original with run := fun args g previous =>
      let before := original.run args g previous
      if !(active g) then before else
        before.filter (fun c => c.oecd != .pit) ++
          (revised.run args g previous).filter (fun c => c.oecd == .pit) }

def wrap (rs : List HouseholdConcepts.Rule) (ds : List HouseholdConcepts.DispRule) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m rs ds] }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap HouseholdConcepts.rules25 HouseholdConcepts.disp25 d.base,
    years := d.years.map fun m =>
      if m.year.toNat?.getD 2026 >= 2026 then wrap HouseholdConcepts.rules26 HouseholdConcepts.disp26 m
      else wrap HouseholdConcepts.rules25 HouseholdConcepts.disp25 m }

end PtGlobal.ProfessionalRevenue
