import CdGlobal.Corporate
import CdGlobal.Social
import CdGlobal.Y2026.Pit.Basic

/-!
# CdGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cd_loi23-053_is_irpp_jo20231229_dgi_20261127_ocr_eng.txt (sha256 52f94f8909fe1b82, offset 83645), in force: 2026: "Le taux de I'impét sur les Sociétés est fixe 4 30 % du bénéfice net imposable.". Reviewed. -/
-- provenance: statute (Loi 23/053 art. 56, OCR: "Le taux de l'impôt sur les Sociétés est fixé à 30 % du bénéfice net imposable"; text in force 2026, Loi 23/053 as kept by the 2026 model)
theorem anchor_CdGlobal_citR_o5 : CdGlobal.citR.sched = TaxKernel.Schedule.flat 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cd_loi23-053_is_irpp_jo20231229_dgi_20261127_ocr_eng.txt (sha256 52f94f8909fe1b82, offset 128363), in force: 2026: "1) 3% pour fa tranche de revenus de 0,00 Fo 4 1.944.000,00 Fc 2) 15 % pour ta tranche". Reviewed. -/
-- provenance: statute (Loi 23/053 art. 118, OCR: "3% ... de 0,00 à 1.944.000,00 Fc"; "15 % ... de 1.944.001,00 Fc à 21.600.000,00"; "30 % ... de 21.600.001,00 FC à 43.200.000,00 FC"; "40 % pour la tranche de revenus excédant 43.200.000,00 FC" (40 % OCR-garbled as "4y -40~%"); text in force 2026, Loi 23/053 as kept by the 2026 model)
theorem anchor_CdTax26_sched_o5 : CdTax26.sched = TaxKernel.Schedule.ofList [(0, 300), (1944000, 1500), (21600000, 3000), (43200000, 4000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cd_loi23-053_is_irpp_jo20231229_dgi_20261127_ocr_eng.txt (sha256 52f94f8909fe1b82, offset 128617), in force: 2026: "3) 30 % pour la tranche de revenus de 21.600,001,00 FC a 43.200.000,00 FC". Reviewed. -/
-- provenance: statute (Loi 23/053 art. 118 3): "30 % pour la tranche de revenus de 21.600.001,00 FC à 43.200.000,00 FC"; text in force 2026, Loi 23/053 as kept by the 2026 model)
theorem anchor_CdTax26_thirdBracketTop_o5 : CdTax26.thirdBracketTop = 43200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cd_loi23-053_is_irpp_jo20231229_dgi_20261127_ocr_eng.txt (sha256 52f94f8909fe1b82, offset 128753), in force: 2026: "En aucun cas, limpét total ne peut excéder 30 % du revenu imposable.". Reviewed. -/
-- provenance: statute (Loi 23/053 art. 118 in fine: "En aucun cas, l'impôt total ne peut excéder 30 % du revenu imposable"; text in force 2026, Loi 23/053 as kept by the 2026 model)
theorem anchor_CdTax26_capRate_o5 : CdTax26.capRate = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cd_loi23-053_is_irpp_jo20231229_dgi_20261127_ocr_eng.txt (sha256 52f94f8909fe1b82, offset 131088), in force: 2026: "réduit d'une quotité de 2% pour chacun des membres de la famille 4 charge au sens de article 124 ci-dessous, avec un maximum de 9 personnes.". Reviewed. -/
-- provenance: statute (Loi 23/053 art. 123: "réduit d'une quotité de 2% pour chacun des membres de la famille à charge ... avec un maximum de 9 personnes"; text in force 2026, Loi 23/053 as kept by the 2026 model)
theorem anchor_CdTax26_perDependant_o5 : CdTax26.perDependant = 200 ∧ CdTax26.maxDependants = 9 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cd_cnss_recueil_decret18-041_20261128.txt (sha256 5bdd19a2e1b7106f, offset 105850), in force: Décret n° 18/041 du 24 novembre 2018 fixant les taux de cotisations dues à la CNSS (CNSS Recueil de textes légaux et réglementaires, cnss.cd PDF, fetched 28.11.2026; copied by A25 from exchange/law/CD + ARCHIVE_INDEX), arts. 2-4: prestations aux familles 6,5 % employer; pensions 10 % = 5 % employer + 5 % worker; risques professionnels 1,5 % employer; no ceiling: "Article 2 Le taux des cotisations sociales dues à la Caisse Nationale de Sécurité Sociale au titre de la branche des prestations aux familles est fixé à 6,5 %, à charge exclusive de l'employeur. Article 3 Le taux des cotisations sociales dues à la Caisse Nationale de Sécurité Sociale au titre de la branche des pensions est fixé à 10% réparti comme suit : - 5% à charge de l'employeur ; - 5% à charg". Reviewed. -/
theorem anchor_CdTax26_cnssWorkerBp_a25 : CdTax26.cnssWorkerBp = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cd_cnss_recueil_decret18-041_20261128.txt (sha256 5bdd19a2e1b7106f, offset 105850), in force: Décret n° 18/041 du 24 novembre 2018 fixant les taux de cotisations dues à la CNSS (CNSS Recueil de textes légaux et réglementaires, cnss.cd PDF, fetched 28.11.2026; copied by A25 from exchange/law/CD + ARCHIVE_INDEX), arts. 2-4: prestations aux familles 6,5 % employer; pensions 10 % = 5 % employer + 5 % worker; risques professionnels 1,5 % employer; no ceiling; employer total 6,5 + 5 + 1,5 = 13 % (fixture payroll 1 000 000): "Article 2 Le taux des cotisations sociales dues à la Caisse Nationale de Sécurité Sociale au titre de la branche des prestations aux familles est fixé à 6,5 %, à charge exclusive de l'employeur. Article 3 Le taux des cotisations sociales dues à la Caisse Nationale de Sécurité Sociale au titre de la branche des pensions est fixé à 10% réparti comme suit : - 5% à charge de l'employeur ; - 5% à charg". Reviewed. -/
theorem anchor_CdGlobal_cnss_a25 : ((CdGlobal.cnss.run [] CdGlobal.cnssT []).map (·.due)) = [1000000 * (65 + 50 + 15) / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cd_loi23-053_is_irpp_jo20231229_dgi_20261127_ocr_eng.txt (sha256 52f94f8909fe1b82, offset 128179), in force: Loi n° 23/053 du 30 novembre 2023 relative à l'IS et à l'IRPP (JO RDC numéro spécial 29.12.2023; DGI scan, OCR by MQ7 in cd/law; snippets keep the OCR spelling), in force for 2026 by art. 153 (« après vingt-quatre mois à compter du 31 décembre de l'année de sa promulgation »); applied by the LF 2026 n° 25/060 (arts. 40-44 add arts. 149 bis-quinquies to it; no LF 2026 article sets a wage minimum); art. 118 1): 3 % on the first band to 1 944 000 FC, income rounded down to the thousand; 600 000 -> 18 000 (art. 150 rounding to 100 FC leaves it): "Article 118 : L'Impét sur fe Revenu des Personnes Physiques est calculé par application du baréme ci-aprés, sur le revenu net global arrondi au millier de Francs congolais inférieur - 1) 3% pour fa tranche de revenus de 0,00 Fo 4 1.944.000,00 Fc". Reviewed.Q7. -/
theorem anchor_CdTax26_irpp_firstBand_mq7 : CdTax26.irpp 600000 0 = 600000 * 3 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cd_loi23-053_is_irpp_jo20231229_dgi_20261127_ocr_eng.txt (sha256 52f94f8909fe1b82, offset 143221), in force: Loi n° 23/053 du 30 novembre 2023 relative à l'IS et à l'IRPP (JO RDC numéro spécial 29.12.2023; DGI scan, OCR by MQ7 in cd/law; snippets keep the OCR spelling), in force for 2026 by art. 153 (« après vingt-quatre mois à compter du 31 décembre de l'année de sa promulgation »); applied by the LF 2026 n° 25/060 (arts. 40-44 add arts. 149 bis-quinquies to it; no LF 2026 article sets a wage minimum); art. 152 2° abrogates titles III and IV of O.-L. 69/009 (IV = impôt sur les revenus professionnels, whose art. 84 § 4 set the IPR monthly minimum, 2 500 FC since LF 23/056 art. 35); arts. 118-119 (barème, monthly employer withholding) set no minimum; art. 122's minimum (1 % of turnover) covers business, professional and agricultural profits only: a wage of 800 000 a year pays 3 % = 24 000, not 12 x 2 500 = 30 000: "Article 152 : Sont abrogées, toutes fes dispositions antérieures contraires 4 la présente Loi, spéciatement : 1. FOrdonnance-loi n° 69/007 du 10 février 1969 relative a Timpdt exceptionnel sur les rémunérations du personnel expatrié ; 2, les dispositions des titres Hl et IV de l'Ordonnance-lof n° 69/009 du 10 février 1969 relative aux impéts cédulaires sur les revenus ;". Reviewed.Q7. -/
theorem anchor_CdTax26_irpp_noWageMinimum_mq7 : CdTax26.irpp 800000 0 = 800000 * 3 / 100 ∧ CdTax26.irpp 800000 0 < 12 * 2500 := by decide
