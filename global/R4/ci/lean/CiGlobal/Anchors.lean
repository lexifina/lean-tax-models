import CiGlobal.Capital
import CiGlobal.Corporate
import CiGlobal.Property
import CiGlobal.Y2026.Consumption

/-!
# CiGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_lf2025-987_annexe_fiscale_2026_dgbf.txt (sha256 7bfe0972f0b0f3da, offset 186229), in force: Loi de finances n° 2025-987 du 19 décembre 2025, Annexe 1 (annexe fiscale 2026, enacted), in force 1 January 2026: art. 26 rewrites CGI art. 419 3 and art. 1085 3°: floor 20 000 F per 1 000 cigarettes (customs-union-linked origin); the 1 000 000 factor is the scale of quantity (thousandths of a cigarette) × 1 000 cigarettes: "1/ Le troisième paragraphe du 3 de l’article 419 du Code général des Impôts est modifié et nouvellement rédigé comme suit : « Cette valeur ne peut être inférieure à : - 20 000 francs les 1000 cigarettes pour les produits fabriqués dans un Etat lié à la Côte d’Ivoire par un accord d’union douanière ;". Reviewed. -/
theorem anchor_CiGlobal_Y2026_cigaretteFloorPer1000Linked26_o4 : CiGlobal.Y2026.cigaretteFloorPer1000Linked26 = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_lf2025-987_annexe_fiscale_2026_dgbf.txt (sha256 7bfe0972f0b0f3da, offset 146741), in force: Loi de finances n° 2025-987 du 19 décembre 2025, Annexe 1 (annexe fiscale 2026, enacted), in force 1 January 2026: art. 18 rewrites CGI art. 158 al. 1: 9 % of rental value (individuals; 11 % companies handled as a note in Y2026/Property): "Le taux de l’impôt sur le patrimoine foncier des immeubles bâtis et non bâtis productifs de revenus fonciers est fixé à 9% de la valeur locative. Il est porté à 11% en ce qui concerne les entreprises et les personnes morales.". Reviewed. -/
theorem anchor_CiGlobal_ipfLet_o4 : (CiGlobal.ipfLet.run [] CiGlobal.ipfLetT []).map (·.due) = [1000000 * 9 / 100, 10000 * 9 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_lf2025-987_annexe_fiscale_2026_dgbf.txt (sha256 7bfe0972f0b0f3da, offset 146973), in force: Loi de finances n° 2025-987 du 19 décembre 2025, Annexe 1 (annexe fiscale 2026, enacted), in force 1 January 2026: art. 18 keeps CGI art. 158 al. 2 at 0,5 % of market value (owner-occupied main home, CGI 2025 al. 2 list 'une seule habitation occupée par le propriétaire à titre d’habitation principale'): "au deuxième paragraphe, remplacer « Il est de 0,5% » par « Ce taux est de 0,5% »". Reviewed. -/
theorem anchor_CiGlobal_ipfHome_o4 : (CiGlobal.ipfHome.run [] CiGlobal.ipfHomeT []).map (·.due) = [1000000 * 5 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_cgi2026_dgi_page-50_art182-183_20261127.txt (sha256 6ec7c1bb77c579d7, offset 603), in force: Code général des impôts de Côte d'Ivoire, édition 2026 (DGI, cgici.com/V2026, copied by A24 from exchange/law/CI + ARCHIVE_INDEX): art. 182: IRVM 17 % on dividends received by individuals (1 000 000 F -> 170 000): "Ce taux est porté à 17 % en ce qui concerne les revenus ci-dessus dont le bénéficiaire est une personne physique. Ce taux s’applique aux distributions effectuées à partir de l’année 2025.". Reviewed. -/
theorem anchor_CiGlobal_irvmDiv_a24 : (CiGlobal.irvmDiv.run [] CiGlobal.irvmDivT []).map (·.due) = [1000000 * 17 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_cgi2026_dgi_page-57_art193_20261128.txt (sha256 337f495dd348eb29, offset 104), in force: Code général des impôts de Côte d'Ivoire, édition 2026 (DGI, cgici.com/V2026, copied by A24 from exchange/law/CI + ARCHIVE_INDEX): art. 193 2° a)-b): deposits up to one year and current accounts of individuals with banks in Côte d'Ivoire 13,5 % (1 000 000 F -> 135 000): "Le taux de l'impôt sur le revenu des créances est fixé à 18 %. 2 °- Toutefois, en ce qui concerne les intérêts, arrérages, et autres produits de dépôts et des comptes courants visés à l'article 192 précédent, ouverts dans les écritures d'un banquier ou d'une maison de banque, d'un agent de change ou d'un courtier en valeurs mobilières, établis en Côte d'Ivoire, ce taux est ramené comme suit : a) C". Reviewed. -/
theorem anchor_CiGlobal_ircInt_a24 : (CiGlobal.ircInt.run [] CiGlobal.ircIntT []).map (·.due) = [1000000 * 135 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_cgi2026_page15_art92_dgi_cgici_20261127.txt (sha256 dbb1aa135f36e7e1, offset 1390), in force: Code général des impôts 2026 (DGI site cgici.com V2026, page 15, art. 92, with the LF 2026 notes; copied by A25 from exchange/law/CI + ARCHIVE_INDEX): non-residents' BNC, 20 % deduction and 25 % rate, i.e. 20 % of the gross (services and royalty rules): "d) Le montant net des sommes imposables est déterminé en appliquant aux encaissements bruts une déduction de 20 %. En ce qui concerne les produits des représentations et concerts visés à l'alinéa c) précédent, les encaissements bruts sont au préalable diminués des droits et taxes frappant les entrées; il en est de même du produit des opérations grevées d'une taxe sur le chiffre d'affaires. e) En c". Reviewed. -/
theorem anchor_CiGlobal_whtR_art92_a25 : (CiGlobal.whtR.rules.take 2).map (·.rateBp) = [25 * (100 - 20), 25 * (100 - 20)] := by decide
