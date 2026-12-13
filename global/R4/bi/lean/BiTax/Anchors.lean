import BiTax.Basic

/-!
# BiTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_ir_2020_bob12ter.txt (sha256 e75e50c8e200b453, offset 22170), in force: Loi n°1/14 du 24 décembre 2020 (IR) art. 21; LF 2025/26 (art. 137-149) and LF 2026/27 derogations do not touch art. 21; in force 2026: "imposé par tranches selon le tableau suivant : Revenu annuel net Taux d’imposition imposable (en francs burundais) De A 0 1.800.000 0% 1.800.001 3.600.000 20% de la part qui dépasse 1.800 000 30% de la part qui 3.600.001 et plus dépasse 3.600 000". Reviewed.B. -/
theorem anchor_BiTax_sched : BiTax.sched = TaxKernel.Schedule.ofList [(0,0),(1800000,20*100),(3600000,30*100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lf2026_27_ocr.txt (sha256 93fe8200b3c9a8b1, offset 113559), in force: Loi n°1/14 du 24 déc. 2020 art. 122 as restated by LF 2025/26 art. 148 and LF 2026/27 art. 156 (from 1 July 2026): 15 %: "Article 156 Par dérogation aux dispositions de l’article 122 de la loi n°1/14 du 24 décembre 2020 portant modification de la loi n°1/02 du 24 janvier 2013 relative aux impéts sur les revenus, cet article est modifié comme suit : “ et { 47 Loi de finances 2026/2027 Une retenue de quinze pour cent (15%) est prati". Reviewed.B. -/
theorem anchor_BiTax_withholdingRate : BiTax.withholdingRate = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_ir_2020_bob12ter.txt (sha256 e75e50c8e200b453, offset 31830), in force: Loi n°1/14 du 24 déc. 2020 art. 33 3° (15 %) and 4° (60 %) of base salary; not derogated by LF 2025/26 or 2026/27; in force 2026. Condition 'sauf déplacement en nature' not modelled (model sums 15+60 as one cap): "3° les frais de déplacement ne dépassant pas 15% du salaire de base sauf si le salarié bénéficie d’un déplacement en nature de son employeur; 4° le loyer ou indemnités compensatoires ne dépassant pas 60% du salaire de base". Reviewed.B. -/
theorem anchor_BiTax_allowedAllowances : BiTax.allowedAllowances 2000000 1000000 = 1000000 * (15 + 60) / 100 ∧ BiTax.allowedAllowances 2000000 100000 = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/inss_calcul_cotisations.txt (sha256 d6bf35b6091e691d), in force: INSS Calcul des cotisations (inss.gov.bi, 13.4.2026): "La cotisation de la branche des pensions est répartie entre le travailleur (4 %) et son employeur (6 %)"; "un plafond de 450.000 FBU dans le régime des pensions ... (par mois et par travailleur)". Reviewed.B. -/
theorem anchor_BiTax_inssEmployee : BiTax.inssEmployeeBp = 4 * 100 ∧ BiTax.inssCapYear = 12 * 450000 := by decide
