import BjTax.Params

/-!
# BjTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 151506), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 125 1): 0 % to 60 000, 10 % to 150 000, 15 % to 250 000, 19 % to 500 000, 30 % above (monthly): "Article 125 : 1) L’impôt est calculé par application à la base d’imposition des taux progressifs suivants : - 0% pour la tranche inférieure ou égale à 60 000 francs CFA ; - 10% pour la tranche comprise entre 60 001 et 150 000 francs CFA ; - 15% pour la tranche comprise entre 150 001 et 250 000 francs CFA ; 61 - 19% pour la tranche comprise entre 250 001 et 500 000 francs CFA ; - 30% pour la tranch". Reviewed. -/
theorem anchor_BjTax_monthly_a25 : BjTax.monthly = TaxKernel.Schedule.ofList [(0, 0), (60000, 10 * 100), (150000, 15 * 100), (250000, 19 * 100), (500000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 151506), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 125 1) first band (0 % to 60 000), the art. 125 2) June ORTB exemption threshold: "Article 125 : 1) L’impôt est calculé par application à la base d’imposition des taux progressifs suivants : - 0% pour la tranche inférieure ou égale à 60 000 francs CFA". Reviewed. -/
theorem anchor_BjTax_firstBand_a25 : BjTax.firstBand = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 151941), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 125 2): ORTB levy 1 000 on the March pay, 3 000 on the June pay, waived within the first band: "2) L’impôt résultant de l’application du barème ci-dessus est majoré d’une redevance au profit de l’office de radiodiffusion et télévision du Bénin de : - mille (1 000) francs CFA sur le salaire du mois de mars ; - trois mille (3 000) francs CFA sur le salaire du mois de juin. Les personnes dont le montant du revenu imposable n’excède pas la première tranche du barème de l’impôt sont exonérées du ". Reviewed. -/
theorem anchor_BjTax_ortbJune_a25 : BjTax.ortbJune = 3000 ∧ BjTax.ortbMarch = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 118974), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 88: 15 %: "Article 88 : Pour les revenus des créances, dépôts et cautionnements, l’impôt est calculé par application à la base d’imposition d’un taux de 15%". Reviewed. -/
theorem anchor_BjTax_interestRate_a25 : BjTax.interestRate = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 116891), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 86 1): 5 % for share gains of individuals: "Article 86 : Pour les revenus des valeurs mobilières autres que les obligations, l’impôt est calculé comme suit : 1) 5% pour : - les dividendes distribués aux associés non-résidents en République du Bénin à moins qu’une convention visant l’élimination de la double imposition entre la République du Bénin et le pays desdits associés ne prévoit un taux d’imposition plus favorable. Dans ce 47 cas, la ". Reviewed. -/
theorem anchor_BjTax_shareGainRate_a25 : BjTax.shareGainRate = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 133137), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 104: 12 % plus an ORTB levy of 4 000: "Article 104 : 1) Le taux de l’impôt sur les revenus fonciers est fixé à 12%. 2) L’impôt résultant de l’application du taux ci-dessus est majoré d’une redevance de quatre mille (4 000) francs CFA". Reviewed. -/
theorem anchor_BjTax_irfRate_a25 : BjTax.irfRate = 12 * 100 ∧ BjTax.irfOrtb = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 133137), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 104 2): ORTB levy 4 000 on the IRF: "Article 104 : 1) Le taux de l’impôt sur les revenus fonciers est fixé à 12%. 2) L’impôt résultant de l’application du taux ci-dessus est majoré d’une redevance de quatre mille (4 000) francs CFA". Reviewed. -/
theorem anchor_BjTax_irfOrtb_a25 : BjTax.irfOrtb = 4000 := by decide
