import SnTax.Params

/-!
# SnTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 212999), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "b) d’un abattement forfaitaire de 30 % représentatif des cotisations versées à titre obligatoire pour la constitution d’une retraite et des frais inhérents à la fonction ou à l’emploi, sans que ce montant ne puisse dépasser 900 000 francs". Reviewed. -/
theorem anchor_SnTax_wageAbatRate_o4 : SnTax.wageAbatRate = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 212999), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "b) d’un abattement forfaitaire de 30 % représentatif des cotisations versées à titre obligatoire pour la constitution d’une retraite et des frais inhérents à la fonction ou à l’emploi, sans que ce montant ne puisse dépasser 900 000 francs". Reviewed. -/
theorem anchor_SnTax_wageAbatCap_o4 : SnTax.wageAbatCap = 900000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 204501), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "il est fait application d'un abattement égal à 40 % des pensions et rentes viagères, sans être inférieur à 1.800.000 de FCFA". Reviewed. -/
theorem anchor_SnTax_pensionAbatRate_o4 : SnTax.pensionAbatRate = 40 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 204501), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "il est fait application d'un abattement égal à 40 % des pensions et rentes viagères, sans être inférieur à 1.800.000 de FCFA". Reviewed. -/
theorem anchor_SnTax_pensionAbatMin_o4 : SnTax.pensionAbatMin = 1800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 125100), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "c. une déduction forfaitaire fixée à 30 % des revenus bruts". Reviewed. -/
theorem anchor_SnTax_rentalAbatRate_o4 : SnTax.rentalAbatRate = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 128372), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "dont le montant brut locatif annuel n'excède pas trente (30) millions de francs". Reviewed. -/
theorem anchor_SnTax_cgfLimit_o4 : SnTax.cgfLimit = 30000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 132504), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "En aucun cas, le montant de la contribution globale foncière ne peut être inférieur à 30.000 francs". Reviewed. -/
theorem anchor_SnTax_cgfMin_o4 : SnTax.cgfMin = 30000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 114081), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "dans la limite de 0,50 % du revenu net avant déduction des charges prévues au présent article". Reviewed. -/
theorem anchor_SnTax_giftCapRate_o4 : SnTax.giftCapRate = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 222991), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "Toutefois, le montant de l'impôt ne peut excéder 43 % du revenu imposable". Reviewed. -/
theorem anchor_SnTax_taxCapRate_o4 : SnTax.taxCapRate = 43 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 221728), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026), in force 2026: the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) cites none of arts. 55, 68, 75, 78, 164, 168, 173, 174 (checked by grep, O4): "Ce taux est ramené à 8 % pour les intérêts, arrérages et autres produits des comptes de dépôts et des comptes courants". Reviewed. -/
theorem anchor_SnTax_bankInterestRate_o4 : SnTax.bankInterestRate = 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 220116), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026); the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) amends none of the articles cited: art. 173-1 (Loi 2022-19): "Article 173. Taux d’imposition à l’Impôt sur le Revenu 1. (Loi n° 2022-19 du 27 mai 2022). Pour le calcul de l'impôt, le revenu imposable, arrondi au millier de franc inférieur, est soumis au barème progressif suivant : Tranche Taux 0 - 630 000 0% 630 001 - 1 500 000 20% 1 500 001 - 4 000 000 30% 4 000 001 - 8 000 000 35% 8 000 001 - 13 500 000 37% 13 500 001 - 50 000 000 40% + 50 000 000 43%". Reviewed. -/
theorem anchor_SnTax_sched : SnTax.sched = TaxKernel.Schedule.ofList [(0, 0), (630000, 20 * 100), (1500000, 30 * 100), (4000000, 35 * 100), (8000000, 37 * 100), (13500000, 40 * 100), (50000000, 43 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 222358), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026); the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) amends none of the articles cited: art. 174-1 (number of parts x 2 in the model): "Article 174. Réduction d’impôt pour charge de famille 1. Sur le montant de l’impôt liquidé conformément au 1 de l’article 173, il est appliqué une réduction pour charges de famille, en fonction du nombre de parts dont dispose le contribuable, sur la base du tableau suivant qui détermine les taux, ainsi que les montants minimum et maximum de la réduction : Nombre de parts Taux Minimum Maximum 1 0% ". Reviewed. -/
theorem anchor_SnTax_redTable : SnTax.redTable = [(2, 0, 0, 0), (3, 10 * 100, 100000, 300000), (4, 15 * 100, 200000, 650000), (5, 20 * 100, 300000, 1100000), (6, 25 * 100, 400000, 1650000), (7, 30 * 100, 500000, 2030000), (8, 35 * 100, 600000, 2490000), (9, 40 * 100, 700000, 2755000), (10, 45 * 100, 800000, 3180000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 339370), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026); the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) amends none of the articles cited: TRIMF table: "Tranches de revenus TRIMF 0 599 999 900 600 000 999 999 3 600 1 000 000 1 999 999 4 800 2 000 000 6 999 999 12 000 7 000 000 11 999 999 18 000 12 000 000 et plus 36 000". Reviewed. -/
theorem anchor_SnTax_trimfTable : SnTax.trimfTable = [(12000000, 36000), (7000000, 18000), (2000000, 12000), (1000000, 4800), (600000, 3600), (0, 900)] := by decide
