import DjTax.Basic

/-!
# DjTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_lf2022.txt (sha256 df2d4d4b7502ea49, offset 5492), in force: Loi de finances n° 142/AN/21 art. 7 (CGI art. 15 monthly ITS scale), not amended by LF 2024-2026: 2 345 000 -> 600 + 2 400 + 15 000 + 33 000 + 75 000 + 120 000 + 350 000 + 345 000 × 45 % = 751 250: "Article 7 : L’article 15 relatif au barème et aux taux de l’impôt sur les Traitements et Salaires est modifié comme suit : – Pour la fraction de revenu inférieur à 30 000 : 2% – Pour la fraction de revenu comprise entre 30 000 à 50 000 : 12% – Pour la fraction de revenu comprise entre 50 001 à 150 000 : 15% – Pour la fraction de revenu comprise entre 150 001 à 300 000 : 22% – Pour la fraction de r". Reviewed. -/
theorem anchor_DjTax_sched_o4 : DjTax.sched.tax TaxKernel.Rule.unitHalfUp 2345000 = 30000 * 2 / 100 + 20000 * 12 / 100 + 100000 * 15 / 100 + 150000 * 22 / 100 + 300000 * 25 / 100 + 400000 * 30 / 100 + 1000000 * 35 / 100 + 345000 * 45 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_lf2016.txt (sha256 8f55748374f88121, offset 6631), in force: Loi de finances n° 120/AN/15 art. 7 wording of CGI art. 15 (rémunérations supérieures à 50 000 FDJ); LF 2022 art. 7 rewrote the scale of art. 15; the model applies the threshold only behind the optional input flag itsThreshold50000: "supérieures à 50.000 FDJ". Reviewed. -/
theorem anchor_DjTax_threshold2021_o4 : DjTax.threshold2021 = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_lf2022.txt (sha256 df2d4d4b7502ea49, offset 5492), in force: LF 2022 art. 7 scale and CGI 2008 art. 14 (fraction below 5 000 FD dropped): 2 345 678 -> 2 345 000 -> 751 250 (see sched): "Article 7 : L’article 15 relatif au barème et aux taux de l’impôt sur les Traitements et Salaires est modifié comme suit : – Pour la fraction de revenu inférieur à 30 000 : 2% – Pour la fraction de revenu comprise entre 30 000 à 50 000 : 12% – Pour la fraction de revenu comprise entre 50 001 à 150 000 : 15% – Pour la fraction de revenu comprise entre 150 001 à 300 000 : 22% – Pour la fraction de r". Reviewed. -/
theorem anchor_DjTax_itsMonth_o4 : DjTax.itsMonth false 2345678 = 30000 * 2 / 100 + 20000 * 12 / 100 + 100000 * 15 / 100 + 150000 * 22 / 100 + 300000 * 25 / 100 + 400000 * 30 / 100 + 1000000 * 35 / 100 + 345000 * 45 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_decret2020-208_cnss_taux_jo15-2020_20261128.txt (sha256 04265ed4553b21e9, offset 3410), in force: Décret n° 2020-208/PR/MTRA art. 4 (JO n° 15 du 13.8.2020, in force from 11.8.2020; journalofficiel.dj, fetched 28.11.2026; copied by A25 from exchange/law/DJ + ARCHIVE_INDEX; the CNSS page cnss.dj (27.11.2026) states the same rates as current): régime général retraite 4 % employer + 4 % employee: "Article 4 : Les taux applicables aux différents régimes de la Caisse Nationale de Sécurité Sociale sont arrêtés par la Caisse Nationale de Sécurité Sociale comme suit : Régime Général Régime Zone Franche Régime Indépendant Catégorie de prestation Tx Part Patronale Tx Part Salariale Total Tx Part Patronale Tx Part Salariale Total Tx Part Patronale Tx Part Salariale Total 1-Prestation familiale 5.5%". Reviewed. -/
theorem anchor_DjTax_cnssRetraiteBp_a25 : DjTax.cnssRetraiteBp = 4 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_decret2020-208_cnss_taux_jo15-2020_20261128.txt (sha256 04265ed4553b21e9, offset 3410), in force: Décret n° 2020-208/PR/MTRA art. 4 (JO n° 15 du 13.8.2020, in force from 11.8.2020; journalofficiel.dj, fetched 28.11.2026; copied by A25 from exchange/law/DJ + ARCHIVE_INDEX; the CNSS page cnss.dj (27.11.2026) states the same rates as current): assurance maladie obligatoire (soins) 5 % employer + 2 % employee: "Article 4 : Les taux applicables aux différents régimes de la Caisse Nationale de Sécurité Sociale sont arrêtés par la Caisse Nationale de Sécurité Sociale comme suit : Régime Général Régime Zone Franche Régime Indépendant Catégorie de prestation Tx Part Patronale Tx Part Salariale Total Tx Part Patronale Tx Part Salariale Total Tx Part Patronale Tx Part Salariale Total 1-Prestation familiale 5.5%". Reviewed. -/
theorem anchor_DjTax_cnssSoinsBp_a25 : DjTax.cnssSoinsBp = 2 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_arrete2015-605_cnss_plafond_jo19-2015_20261128.txt (sha256 c49db75695b41707, offset 2780), in force: Arrêté n° 2015-605/PR/MTRA art. 1 (JO n° 19 du 15.10.2015; journalofficiel.dj, fetched 28.11.2026; copied by A25 from exchange/law/DJ + ARCHIVE_INDEX; the CNSS page cnss.dj (27.11.2026) states the same rates as current): retirement uncapped, other schemes capped at 400 000 FDJ a month: "Article 1er : Les rémunérations mensuelles entrant en compte pour la détermination de l’assiette des cotisations dues à la Caisse Nationale de Sécurité Sociale, sont déplafonnées en ce qui concerne les régimes de retraites. Elles sont plafonnées à 400.000 FDJ pour les autres régimes". Reviewed. -/
theorem anchor_DjTax_cnssCapMonth_a25 : DjTax.cnssCapMonth = 400000 ∧ DjTax.cnssWorker 1200000 = 1200000 * 4 / 100 + 1200000 * 2 / 100 ∧ DjTax.cnssWorker 6000000 = 6000000 * 4 / 100 + 12 * 400000 * 2 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_loi109-an-15_amu_jo23-2015_20261128.txt (sha256 e18553881d42bc67, offset 2771), in force: Loi n° 109/AN/15/7ème L art. 1 amending loi n° 24/AN/14/7ème L art. 17 (JO n° 23 du 15.12.2015; journalofficiel.dj, fetched 28.11.2026; copied by A25 from exchange/law/DJ + ARCHIVE_INDEX): pensions above 150 000 FDJ a quarter pay 3 % to the AMU; below, free: "Les retraités et les bénéficiaires des pensions de survivants ayant une pension supérieure à 50 000 fdj mensuels verseront à l’organisme gestionnaire, une contribution à l’AMU de 7% du montant de leur pension par voie de retenue sur les pensions ; * Les retraités ayant une pension inférieure à 50.000 Fdj sont pris en charge gratuitement". Reviewed. -/
theorem anchor_DjTax_amuPensionBp_a25 : DjTax.amuPensionBp = 3 * 100 ∧ DjTax.amuPension 8915625 = 8915625 * 3 / 100 ∧ DjTax.amuPension 600000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_loi109-an-15_amu_jo23-2015_20261128.txt (sha256 e18553881d42bc67, offset 2771), in force: Loi n° 109/AN/15/7ème L art. 1 amending loi n° 24/AN/14/7ème L art. 17 (JO n° 23 du 15.12.2015; journalofficiel.dj, fetched 28.11.2026; copied by A25 from exchange/law/DJ + ARCHIVE_INDEX): threshold 150 000 FDJ a quarter: "Les retraités et les bénéficiaires des pensions de survivants ayant une pension supérieure à 50 000 fdj mensuels verseront à l’organisme gestionnaire, une contribution à l’AMU de 7% du montant de leur pension par voie de retenue sur les pensions ; * Les retraités ayant une pension inférieure à 50.000 Fdj sont pris en charge gratuitement". Reviewed. -/
theorem anchor_DjTax_amuQuarterFloor_a25 : DjTax.amuQuarterFloor = 150000 := by decide
