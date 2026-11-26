import AdGlobal.Y2026.Model

/-! National CASS pension-beneficiary contributions,2025/2026. Llei17/2008 art106:
"la quantitat que es percep com a pensió"; "un3% que assumeix la persona beneficiària".
Only declared CASS retirement or lifetime widow pensions. Source URL/hash, dates,
eligibility and rounding scope: owners/AD/RETIREE_REVIEW.md. -/
namespace AdGlobal.PensionSocial
open TaxKernel TaxKernel.Global

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    let amount := AdTax.pensionSocial g.household i a.pension
    if amount == 0 then none else
      some (charge .sscSelf "Cotització CASS sobre pensió (persona beneficiària)" (pos a.pension) id
        (fun _ => amount) (event := s!"adult {i + 1}") (level := .social)
        (statute := "Llei17/2008 art106: pensió de jubilació o de viduïtat vitalícia;3% a càrrec de la persona beneficiària;2025/2026"))

def family : Family :=
  { name := "2300 CASS pension beneficiary contributions", covers := [.sscSelf], run := fun _ g _ => charges g }

def model (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }
def dated (d : DatedModel) : DatedModel := { base := model d.base, years := d.years.map model }
end AdGlobal.PensionSocial
