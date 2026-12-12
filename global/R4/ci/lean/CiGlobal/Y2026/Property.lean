import CiGlobal.Property

/-! # Côte d'Ivoire 2026: impôt sur le patrimoine foncier, built property producing rent (4100)

Enacted annexe fiscale to loi n° 2025-987 du 19 décembre 2025, art. 18, as published by DGBF for 2026:
https://www.dgbf.ci/wp-content/uploads/2025/12/Annexe-1-Annexe-Fiscale-2026.pdf
Held copy: jobs/ownci/ci_annexe_fiscale_2026.pdf,
SHA-256 389d981c6b7e46f1b42b13450149147a2bd5a81d51c2b06d5d67477b7f814765.
CGI art. 158 para. 1: « Le taux de l'impôt sur le patrimoine foncier des immeubles bâtis et non bâtis
productifs de revenus fonciers est fixé à 9% de la valeur locative. Il est porté à 11% en ce qui concerne
les entreprises et les personnes morales. » The 9 % individual rule continues in 2026. Art. 34 also
adds a 13 % company rate on a base derived from market value. The company qualification and valuation
needed to choose its basis are not settled by the present input; this family reports no company charge. -/

namespace CiGlobal.Y2026
open TaxKernel TaxKernel.Global

def ipfLet26 : Family :=
  { CiGlobal.ipfLet with
    run := fun args g p =>
      if g.entity == .company then [] else
      ((CiGlobal.ipfLet.run args g p).map fun c =>
        -- CGI 2026 art. 158 para. 1 (annexe fiscale art. 18): « 9% de la valeur locative » for individuals.
        { c with statute := c.statute ++ "; 2026: CGI art. 158 para. 1, loi n° 2025-987 annexe fiscale art. 18: 9 % of rental value for individuals" }) }

def propertyFamilies26 : List Family := [ipfLet26]

def propertyNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company && g.assets.any (·.kind == .realEstate) then
    ["impôt sur le patrimoine foncier 2026 of a company's rented building not computed: enacted loi n° 2025-987 annexe fiscale art. 18 sets 11 % of rental value for companies and legal persons (CGI art. 158 para. 1), while art. 34 adds 13 % on a base derived from market value; applicable company basis and valuation not resolved by the present input"]
  else []

def coT : CanonGlobal := { CiGlobal.ipfLetT with entity := .company }

/- Individuals: 9 % of the rental value in both years (90 000 and 900 on the 2025 test assets). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ipfLet26.run [] CiGlobal.ipfLetT []).map (·.due)) == [90000, 900]
#guard ((CiGlobal.ipfLet.run [] CiGlobal.ipfLetT []).map (·.due)) == [90000, 900]
/- A company: charged at 9 % by the 2025 family, not charged (listed) in 2026. -/
#guard ((ipfLet26.run [] coT []).map (·.due)) == []
#guard ((CiGlobal.ipfLet.run [] coT []).map (·.due)) == [90000, 900]
#guard (propertyNotes26 coT).length == 1
#guard ipfLet26.name == CiGlobal.ipfLet.name

end CiGlobal.Y2026
