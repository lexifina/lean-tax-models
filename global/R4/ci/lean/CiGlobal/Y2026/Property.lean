import CiGlobal.Property

/-! # Côte d'Ivoire 2026: impôt sur le patrimoine foncier, built property producing rent (4100)

Projet d'annexe fiscale à la loi de finances pour la gestion 2026 (DGBF upload 12/2025, copy of 2026-08-13,
read; the enacted LF n° 2025-987 of 19.12.2025 not read), art. 18 and
art. 34 rewrite CGI art. 158 para. 1: « Le taux de l'impôt sur le patrimoine foncier des immeubles bâtis et non bâtis
productifs de revenus fonciers est fixé à 9% de la valeur locative. Ce taux est porté à 11% en ce qui concerne les
entreprises et les personnes morales », and art. 34 adds 13 % « de la base d'imposition déterminée par voie
d'appréciation directe à partir de la valeur marchande » for the buildings of companies and legal persons.
2026 family: individuals keep 9 % of the rental value (B, as in 2025); a company's rented building is not charged and is
listed (11 % on the rental value or 13 % on a base derived from the market value: which applies to a rented company
building, and that base, are not settled by the bill text: builder_query). -/

namespace CiGlobal.Y2026
open TaxKernel TaxKernel.Global

def ipfLet26 : Family :=
  { CiGlobal.ipfLet with
    run := fun args g p =>
      if g.entity == .company then [] else
      ((CiGlobal.ipfLet.run args g p).map fun c =>
        { c with statute := c.statute ++ "; 2026: CGI art. 158 para. 1 as rewritten by the annexe fiscale 2026 art. 18 / 34 (projet, DGBF 12/2025): 9 % for individuals (B)" }) }

def propertyFamilies26 : List Family := [ipfLet26]

def propertyNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company && g.assets.any (·.kind == .realEstate) then
    ["impôt sur le patrimoine foncier 2026 of a company's rented building not computed: annexe fiscale 2026 (projet) sets 11 % of the rental value for companies and legal persons (CGI art. 158 para. 1) and 13 % of a base derived from the market value for their buildings (art. 34): incomplete (builder_query)"]
  else []

def coT : CanonGlobal := { CiGlobal.ipfLetT with entity := .company }

/- Individuals: 9 % of the rental value in both years (90 000 and 900 on the 2025 test assets). -/
#guard ((ipfLet26.run [] CiGlobal.ipfLetT []).map (·.due)) == [90000, 900]
#guard ((CiGlobal.ipfLet.run [] CiGlobal.ipfLetT []).map (·.due)) == [90000, 900]
/- A company: charged at 9 % by the 2025 family, not charged (listed) in 2026. -/
#guard ((ipfLet26.run [] coT []).map (·.due)) == []
#guard ((CiGlobal.ipfLet.run [] coT []).map (·.due)) == [90000, 900]
#guard (propertyNotes26 coT).length == 1
#guard ipfLet26.name == CiGlobal.ipfLet.name

end CiGlobal.Y2026
