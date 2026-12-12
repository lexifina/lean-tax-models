import CmTax.Basic

/-!
# CmTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 175792), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 69 (1): 10 % to 2 000 000, 15 % to 3 000 000, 25 % to 5 000 000, 35 % above (two-column PDF text interleaved); used unchanged for the 2026 key: "Article 69.- (1) Sous réserve des inférieur ou égal à trois (3) milliards de conventions internationales, l’Impôt sur francs CFA. le Revenu des Personnes Physiques Article 71.- L’impôt calculé et le applicable aux salariés est calculé par minimum de perception prévus aux application du barème ci-après sur le articles 69 et 70 ci-dessus sont majorés revenu net des traitements, salaires, de 10 % au ". Reviewed. -/
theorem anchor_CmTax_sched : CmTax.sched = TaxKernel.Schedule.ofList [(0, 1000), (2000000, 1500), (3000000, 2500), (5000000, 3500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 142746), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 29: abattement forfaitaire 500 000 F CFA: "Article 29.- L’assiette de l’Impôt sur le Revenu des Personnes Physiques est 5) les rentes viagères servies en déterminée pour chaque type de revenus représentation de dommages-intérêts en nets catégoriels dont dispose le vertu d’une condamnation prononcée contribuable au titre d’une année judiciairement pour la réparation d’un d’imposition, après abattement d’un préjudice corporel ayant entraîné ". Reviewed. -/
theorem anchor_CmTax_abattement : CmTax.abattement = 500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 144456), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 34: frais professionnels forfaitaires 30 %: "Article 34.- Le montant net du revenu 11) les gratifications allouées aux imposable est déterminé en déduisant du travailleurs à l’occasion de la remise des montant brut des sommes payées et des médailles du travail par le ministère avantages en nature ou en argent chargé du Travail ; accordés, les frais professionnels calculés forfaitairement au taux de 30 %". Reviewed. -/
theorem anchor_CmTax_fraisRate : CmTax.fraisRate = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 145288), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 34 (cap of the 30 % deduction: 4 800 000 a year): "lafonné à FCFA BASE D’IMPOSITION quatre millions huit cent mille (4 800 000) par an". Reviewed. -/
theorem anchor_CmTax_fraisCap : CmTax.fraisCap = 4800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 174664), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 70 (1): revenus des capitaux mobiliers 15 % libératoire: "Article 70.- (1) Pour le cas spécifique en matière de traitements, salaires, des revenus des capitaux mobiliers, il est pensions et rentes viagères, de revenus appliqué un taux libératoire de 15 % sur". Reviewed. -/
theorem anchor_CmTax_rcmRate : CmTax.rcmRate = 1500 := by decide
