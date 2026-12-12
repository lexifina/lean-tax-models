import CmGlobal.Corporate
import CmGlobal.Y2026.Lf2026
import CmGlobal.Y2026.Property
import CmGlobal.Y2026.Req41StampReusePenalty
import CmGlobal.Y2026.Req43CitInstalment
import CmGlobal.Y2026.Req63Book3LocalIgs
import CmGlobal.Y2026.Req66Book3C37C38
import CmGlobal.Y2026.Req96WritCopyFormatFine

/-!
# CmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 127520), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 21 (1) a: acompte 2 % of monthly turnover (réel): "a. Pour les personnes assujetties au vérifications de l’effectivité des marges régime du réel, un acompte pratiquées. représentant 2 % du chiffre". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req43CitInstalment_generalRateBps : CmGlobal.Y2026.Req43CitInstalment.generalRateBps = 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 128294), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 21 (1) c: 14 % of the gross margin (regulated-margin distribution): "Toutefois, l’acompte ci-dessus est de - les importations effectuées par les 14% de la marge brute". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req43CitInstalment_distributionMarginRateBps : CmGlobal.Y2026.Req43CitInstalment.distributionMarginRateBps = 1400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 127153), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 21 (1) c option: 2,2 % of turnover: "Dans ce cas, l’acompte est calculé au taux de 2,2 % appliqué au chiffre". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req43CitInstalment_literalOptionRateBps : CmGlobal.Y2026.Req43CitInstalment.literalOptionRateBps = 220 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1235811), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm), Loi de finances 2026 text of art. 93 quater (1) a-b: 50 000 000 / 30 000 000 F CFA: "Article 93 quater.- (1) Relèvent du régime de l’Impôt Général Synthétique (IGS), les contribuables exerçant une activité à caractère commercial, industriel, artisanal, agropastoral ou non commercial, dont le chiffre d’affaires annuel hors taxes est inférieur à : a. cinquante millions (50 000 000) de FCFA pour les activités commerciales, industrielles, artisanales ou agropastorales ; b. trente mill". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req43CitInstalment_igsThresholdGeneral : CmGlobal.Y2026.Req43CitInstalment.igsThresholdGeneral = 50000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1235811), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 93 quater (1) b: "Article 93 quater.- (1) Relèvent du régime de l’Impôt Général Synthétique (IGS), les contribuables exerçant une activité à caractère commercial, industriel, artisanal, agropastoral ou non commercial, dont le chiffre d’affaires annuel hors taxes est inférieur à : a. cinquante millions (50 000 000) de FCFA pour les activités commerciales, industrielles, artisanales ou agropastorales ; b. trente mill". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req43CitInstalment_igsThresholdLiberal : CmGlobal.Y2026.Req43CitInstalment.igsThresholdLiberal = 30000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1235811), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 93 quater (1) a: "Article 93 quater.- (1) Relèvent du régime de l’Impôt Général Synthétique (IGS), les contribuables exerçant une activité à caractère commercial, industriel, artisanal, agropastoral ou non commercial, dont le chiffre d’affaires annuel hors taxes est inférieur à : a. cinquante millions (50 000 000) de FCFA pour les activités commerciales, industrielles, artisanales ou agropastorales ; b. trente mill". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req63Book3LocalIgs_igsCeilingGeneral : CmGlobal.Y2026.Req63Book3LocalIgs.igsCeilingGeneral = 50000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1235811), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 93 quater (1) b: "Article 93 quater.- (1) Relèvent du régime de l’Impôt Général Synthétique (IGS), les contribuables exerçant une activité à caractère commercial, industriel, artisanal, agropastoral ou non commercial, dont le chiffre d’affaires annuel hors taxes est inférieur à : a. cinquante millions (50 000 000) de FCFA pour les activités commerciales, industrielles, artisanales ou agropastorales ; b. trente mill". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req63Book3LocalIgs_igsCeilingLiberal : CmGlobal.Y2026.Req63Book3LocalIgs.igsCeilingLiberal = 30000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1235811), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 93 quater (1) a: "Article 93 quater.- (1) Relèvent du régime de l’Impôt Général Synthétique (IGS), les contribuables exerçant une activité à caractère commercial, industriel, artisanal, agropastoral ou non commercial, dont le chiffre d’affaires annuel hors taxes est inférieur à : a. cinquante millions (50 000 000) de FCFA pour les activités commerciales, industrielles, artisanales ou agropastorales ; b. trente mill". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req66Book3C37C38_igsCeilingGeneral : CmGlobal.Y2026.Req66Book3C37C38.igsCeilingGeneral = 50000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1235811), in force: CGI édition 2026 (DGI Cameroun, PDF of 15 May 2026, impots.cm) art. 93 quater (1) b: "Article 93 quater.- (1) Relèvent du régime de l’Impôt Général Synthétique (IGS), les contribuables exerçant une activité à caractère commercial, industriel, artisanal, agropastoral ou non commercial, dont le chiffre d’affaires annuel hors taxes est inférieur à : a. cinquante millions (50 000 000) de FCFA pour les activités commerciales, industrielles, artisanales ou agropastorales ; b. trente mill". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req66Book3C37C38_igsCeilingLiberal : CmGlobal.Y2026.Req66Book3C37C38.igsCeilingLiberal = 30000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 558835), in force: CGI édition 2026 (DGI Cameroun, impots.cm) art. 547: 1 500 FCFA for each of the three formats (two-column text interleaved): "Article 547.- Le tarif des papiers timbrés s’agit de navires, de bateaux ou et droits de timbre de dimension énoncés d’aéronefs. aux articles 438 et 444 ci-dessus est fixé SECTION VI : comme ci-après : FRACTIONNEMENT DES DROITS Article 546 ter. - Par dérogation aux Désignation Format Tarif dispositions des articles 304, 312 et 313 Papier 1 500 du présent Code, le montant des droits (42 x 54) regis". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req41StampReusePenalty_dimensionStampTariff : CmGlobal.Y2026.Req41StampReusePenalty.dimensionStampTariff = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 558835), in force: CGI édition 2026 (DGI Cameroun, impots.cm) art. 547: 1 500 FCFA for each format: "Article 547.- Le tarif des papiers timbrés s’agit de navires, de bateaux ou et droits de timbre de dimension énoncés d’aéronefs. aux articles 438 et 444 ci-dessus est fixé SECTION VI : comme ci-après : FRACTIONNEMENT DES DROITS Article 546 ter. - Par dérogation aux Désignation Format Tarif dispositions des articles 304, 312 et 313 Papier 1 500 du présent Code, le montant des droits (42 x 54) regis". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req96WritCopyFormatFine_dimensionStampTariff : CmGlobal.Y2026.Req96WritCopyFormatFine.dimensionStampTariff = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 524896), in force: CGI édition 2026 (DGI Cameroun, impots.cm) art. 494: 6 % per month (every started month counts): "Article 494.- Pour les droits de timbre qui leur sont confiés de manière à assurer perçus par le Service chargé de leur conservation et leur rentabilité dans l’Enregistrement qui ne sont pas majorés les meilleures conditions possibles jusqu’à de pénalités de retard par les textes en la remise de ces biens soit au domaine de vigueur, il est ajouté à compter de la date l’Etat, soit aux héritiers qui". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req41StampReusePenalty_moratoryMonthlyBps : CmGlobal.Y2026.Req41StampReusePenalty.moratoryMonthlyBps = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 775376), in force: CGI édition 2026 (DGI Cameroun, impots.cm) Book III art. C 45: 50 % penalty: "Article C 45.- Le non-règlement des établissement une déclaration sommes dues au titre de l’impôt général récapitulative faisant ressortir son chiffre synthétique dans les délais prévus ci- d’affaires par établissement. dessus entraîne, concomitamment, la (5) La déclaration récapitulative annuelle fermeture d’office et immédiate de donne lieu, le cas échéant, à des l’établissement ou des établisse". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req63Book3LocalIgs_latePenaltyBps : CmGlobal.Y2026.Req63Book3LocalIgs.latePenaltyBps = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 770597), in force: CGI édition 2026 (DGI Cameroun, impots.cm) Book III art. C 38 (2): 50 % abatement for CGA members: "(2) Les tarifs prévus à l'alinéa 1 du présent CFA pour les activités commerciales, article font l'objet d'un abattement de 50%". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req63Book3LocalIgs_cgaAbatementBps : CmGlobal.Y2026.Req63Book3LocalIgs.cgaAbatementBps = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1302736), in force: CGI édition 2026 (DGI Cameroun, impots.cm) Book III art. C 44 (1): 10 000 000 F CFA: "Article C 44.- (1) Les contribuables relevant du régime de l’impôt général synthétique, justifiant d’un chiffre d’affaires égal ou supérieur à dix millions (10 000 000) francs CFA". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req63Book3LocalIgs_smtThreshold : CmGlobal.Y2026.Req63Book3LocalIgs.smtThreshold = 10000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1302736), in force: CGI édition 2026 (DGI Cameroun, impots.cm) Book III art. C 44 (1): 10 000 000 F CFA: "Article C 44.- (1) Les contribuables relevant du régime de l’impôt général synthétique, justifiant d’un chiffre d’affaires égal ou supérieur à dix millions (10 000 000) francs CFA". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req66Book3C37C38_smtThreshold : CmGlobal.Y2026.Req66Book3C37C38.smtThreshold = 10000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 102825), in force: CGI édition 2026 (DGI Cameroun, impots.cm) art. 17 (1): 30 % (two-column text interleaved): "Article 17.- (1) Le taux de l’impôt est ses entreprises ou à défaut au lieu de son principal établissement. fixé à 30 %.". Reviewed. -/
theorem anchor_CmGlobal_is : CmGlobal.is.sched = TaxKernel.Schedule.flat 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 174664), in force: CGI édition 2026 (DGI Cameroun, impots.cm) art. 70 (1): 15 % libératoire on capital income, increased by 10 % CAC under art. 71 ('majorés de 10 % au titre des centimes additionnels communaux', same page): 16,5 %: "Article 70.- (1) Pour le cas spécifique en matière de traitements, salaires, des revenus des capitaux mobiliers, il est pensions et rentes viagères, de revenus appliqué un taux libératoire de 15 % sur". Reviewed. -/
theorem anchor_CmGlobal_ircm : CmGlobal.ircm.rules.map (·.rateBp) = [1500 * 110 / 100, 1500 * 110 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 350689), in force: CGI édition 2026 (DGI Cameroun, impots.cm) art. 225 ter (1): taux général 15 %: "Article 225 ter.- (1) Sous réserve des développement, les titulaires de contrats conventions fiscales internationales, les pétroliers et leurs sous-traitants pour les taux de la Taxe Spéciale sur les revenus rémunérations sur l’assistance, la location sont fixés ainsi qu’il suit : d’équipements, du matériel et toutes autres prestations de services qui leur sont - taux général : 15% ;". Reviewed. -/
theorem anchor_CmGlobal_tsr : CmGlobal.tsr.rules.map (·.rateBp) = [1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1074086), in force: CGI édition 2026 Book III art. C 40 (1) as in the Loi de finances 2026 annex text: classes 11-20, 20 000 to 2 000 000 FCFA by turnover band (below 500 000 ... 30-50 million); both edges of every band: "Article C 40.- (1) L’impôt général synthétique est assis sur le chiffre d’affaires annuel hors taxes et liquidé suivant les tarifs ci-après : Montant à payer Classe Fourchette chiffre d’affaires (FCFA) (FCFA) 11. Inférieur à 500 mille 20 000 12. Égal ou supérieur à 500 mille et inférieur à 1 million 30 000 13. Égal ou supérieur à 1 million et inférieur à 1,5 millions 40 000 14. Égal ou supérieur à". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req63Book3LocalIgs_igsTariffClass : [1, 499999, 500000, 999999, 1000000, 1499999, 1500000, 1999999, 2000000, 2499999, 2500000, 4999999, 5000000, 9999999, 10000000, 19999999, 20000000, 29999999, 30000000, 49999999].map CmGlobal.Y2026.Req63Book3LocalIgs.igsTariffClass = [20000, 20000, 30000, 30000, 40000, 40000, 50000, 50000, 60000, 60000, 150000, 150000, 300000, 300000, 500000, 500000, 1000000, 1000000, 2000000, 2000000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1074086), in force: CGI édition 2026 Book III art. C 40 (1) as in the Loi de finances 2026 annex text: classes 11-20, 20 000 to 2 000 000 FCFA by turnover band (below 500 000 ... 30-50 million); both edges of every band: "Article C 40.- (1) L’impôt général synthétique est assis sur le chiffre d’affaires annuel hors taxes et liquidé suivant les tarifs ci-après : Montant à payer Classe Fourchette chiffre d’affaires (FCFA) (FCFA) 11. Inférieur à 500 mille 20 000 12. Égal ou supérieur à 500 mille et inférieur à 1 million 30 000 13. Égal ou supérieur à 1 million et inférieur à 1,5 millions 40 000 14. Égal ou supérieur à". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req66Book3C37C38_igsTariffClass : [1, 499999, 500000, 999999, 1000000, 1499999, 1500000, 1999999, 2000000, 2499999, 2500000, 4999999, 5000000, 9999999, 10000000, 19999999, 20000000, 29999999, 30000000, 49999999].map CmGlobal.Y2026.Req66Book3C37C38.igsTariffClass = [20000, 20000, 30000, 30000, 40000, 40000, 50000, 50000, 60000, 60000, 150000, 150000, 300000, 300000, 500000, 500000, 1000000, 1000000, 2000000, 2000000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1060930), in force: CGI édition 2026 Book III art. C 13 (nouveau) (1), LF 2026 text: 0,159 % for large companies (floor 5 000 000, cap 2,5 billion), 0,283 % for medium (141 500 / 4 500 000), 0,494 % for small (50 000 / 140 000); points in each tier, tiers at 50 million / 3 billion as in the model (art. 93 quater, not anchored here): "0,159 % sur le chiffre d’affaires des grandes entreprises, pour une contribution plancher de FCFA 5 000 000 et un plafond de FCFA 2,5 milliards ; - 0,283 % sur le chiffre d’affaires des moyennes entreprises, pour une contribution plancher de FCFA 141 500 et un plafond de FCFA 4 500 000 ; - 0,494 % sur le chiffre d’affaires des petites entreprises, pour une contribution plancher de FCFA 50 000 et u". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req66Book3C37C38_patenteSchedule : CmGlobal.Y2026.Req66Book3C37C38.patenteSchedule 5000000 = 50000 ∧ CmGlobal.Y2026.Req66Book3C37C38.patenteSchedule 20000000 = 20000000 * 494 / 100000 ∧ CmGlobal.Y2026.Req66Book3C37C38.patenteSchedule 40000000 = 140000 ∧ CmGlobal.Y2026.Req66Book3C37C38.patenteSchedule 100000000 = 100000000 * 283 / 100000 ∧ CmGlobal.Y2026.Req66Book3C37C38.patenteSchedule 2000000000 = 4500000 ∧ CmGlobal.Y2026.Req66Book3C37C38.patenteSchedule 3000000000 = 5000000 ∧ CmGlobal.Y2026.Req66Book3C37C38.patenteSchedule 10000000000 = 10000000000 * 159 / 100000 ∧ CmGlobal.Y2026.Req66Book3C37C38.patenteSchedule 2000000000000 = 2500000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1218616), in force: CGI du Cameroun édition 2026 (DGI, with the loi de finances 2026 and its circular, law/cgi2026_dgi_full_20261211): art. 21 (1) f. as worded by the LF 2026: 3 %: "f. Pour les entreprises non résidentes du secteur numérique, 3% du montant brut des revenus générés sur le territoire camerounais.". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req43CitInstalment_nonResidentDigitalRateBps : CmGlobal.Y2026.Req43CitInstalment.nonResidentDigitalRateBps = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1233938), in force: CGI du Cameroun édition 2026 (DGI, with the loi de finances 2026 and its circular, law/cgi2026_dgi_full_20261211): art. 92: 5 % (plus 10 % CAC) on public-procurement invoices below 5 000 000 F CFA: "Nonobstant les dispositions de l’article 91 ci-dessus, le taux de retenue à la source au titre de l’acompte est fixé comme suit : - 5 %, majoré de 10 % au titre des centimes additionnels communaux (CAC), sans considération du régime d’imposition du prestataire, pour les factures relatives à la commande publique d’un montant inférieur à cinq millions (5 000 000) de francs CFA ;". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req43CitInstalment_publicProcurementRateBps : CmGlobal.Y2026.Req43CitInstalment.publicProcurementRateBps = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1233938), in force: CGI du Cameroun édition 2026 (DGI, with the loi de finances 2026 and its circular, law/cgi2026_dgi_full_20261211): art. 92: invoices below cinq millions (5 000 000) F CFA: "Nonobstant les dispositions de l’article 91 ci-dessus, le taux de retenue à la source au titre de l’acompte est fixé comme suit : - 5 %, majoré de 10 % au titre des centimes additionnels communaux (CAC), sans considération du régime d’imposition du prestataire, pour les factures relatives à la commande publique d’un montant inférieur à cinq millions (5 000 000) de francs CFA ;". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req43CitInstalment_publicProcurementThreshold : CmGlobal.Y2026.Req43CitInstalment.publicProcurementThreshold = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 2284631), in force: CGI du Cameroun édition 2026 (DGI, with the loi de finances 2026 and its circular, law/cgi2026_dgi_full_20261211): DGI circular LF 2026 para 661 (art. C 38 (4)), from 1.1.2026: 2 % on invoices to private entities: "661. Les entités habilitées à retenir à la source doivent appliquer, lors du règlement des factures des contribuables soumis à l'IGS, les taux suivants : - 2 % sur le montant hors taxes pour les facturations aux entreprises privées ; - 5 % sur le montant hors taxes pour les prestations réalisées avec l’État, les Collectivités Territoriales Décentralisées (CTD) et les établissements publics dans le". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req66Book3C37C38_privateWithholdingBps : CmGlobal.Y2026.Req66Book3C37C38.privateWithholdingBps = 2 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 2284631), in force: CGI du Cameroun édition 2026 (DGI, with the loi de finances 2026 and its circular, law/cgi2026_dgi_full_20261211): DGI circular LF 2026 para 661 (art. C 38 (4)), from 1.1.2026: 5 % on public procurement: "661. Les entités habilitées à retenir à la source doivent appliquer, lors du règlement des factures des contribuables soumis à l'IGS, les taux suivants : - 2 % sur le montant hors taxes pour les facturations aux entreprises privées ; - 5 % sur le montant hors taxes pour les prestations réalisées avec l’État, les Collectivités Territoriales Décentralisées (CTD) et les établissements publics dans le". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Req66Book3C37C38_publicWithholdingBps : CmGlobal.Y2026.Req66Book3C37C38.publicWithholdingBps = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 1304087), in force: CGI du Cameroun édition 2026 (DGI, with the loi de finances 2026 and its circular, law/cgi2026_dgi_full_20261211): art. C 53 as amended by the LF 2026 (circular para 685: applied by value fractions): 0,1 %, 0,2 % from 500 M to 1 000 M, 0,3 % above; points 500 M, 1 000 M, 2 000 M: "Article C 53.- (1) Le taux de la taxe sur la propriété foncière est fixé à 0,1 %. (2) Toutefois, lorsque la valeur totale d’une propriété, ou l’ensemble des propriétés détenues par un même contribuable, excède cinq cents millions (500 000 000) de FCFA, la taxe est perçue selon un barème progressif appliqué ainsi qu’il suit : - de 500 000 000 à 1 000 000 000 de F CFA : 0,2% ; - au-delà de 1 000 000". Reviewed. -/
theorem anchor_CmGlobal_Y2026_tf26 : CmGlobal.Y2026.tf26 500000000 = 500000000 / 1000 ∧ CmGlobal.Y2026.tf26 1000000000 = 500000000 / 1000 + 2 * 500000000 / 1000 ∧ CmGlobal.Y2026.tf26 2000000000 = 500000000 / 1000 + 2 * 500000000 / 1000 + 3 * 1000000000 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2026_dgi_full_20261211.txt (sha256 cd7ff7d02244d531, offset 351053), in force: CGI du Cameroun édition 2026 (DGI, with the loi de finances 2026 and its circular, law/cgi2026_dgi_full_20261211): art. 225 ter (1): TSR taux général 15 %, taux moyen 10 %, taux réduit 3 %: "- taux général : 15% ; rendues au titre des opérations pétrolières - taux moyen : 10% ; - taux réduit : 3% ;". Reviewed. -/
theorem anchor_CmGlobal_Y2026_Lf2026_tierBp : CmGlobal.Y2026.Lf2026.tierBp (Lean.Json.mkObj [("tsrTier", Lean.Json.str "average")]) = 10 * 100 ∧ CmGlobal.Y2026.Lf2026.tierBp (Lean.Json.mkObj [("tsrTier", Lean.Json.str "reduced")]) = 3 * 100 ∧ CmGlobal.Y2026.Lf2026.tierBp (Lean.Json.mkObj []) = 15 * 100 := by decide
