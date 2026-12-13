import DjGlobal.Corporate
import DjGlobal.Property
import DjGlobal.Social
import DjGlobal.Y2026.Model

/-!
# DjGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_arrete83-0207_art2.md (sha256 d586d240f0e4857c, offset 12), in force: Arrêté n° 83-0207/PR/CPS art. 2 (JO n° 1 du 28/02/1983; law-text mirror djibouti-law; cnss.dj page fetched 2026-12-04 states 1,400 FDJ per child per month as current; not amended by LF 2026): 1 400 FD per child per month: "Le taux de l’Allocation Familiale prévu à l’article 5 de la délibération n° 32/7e L du 20 Mai 1969 est fixé à mille quatre cent francs Djibouti (1.400 FD) par enfant et par mois.". Reviewed. -/
theorem anchor_DjGlobal_Y2026_cnssAllocFamMonth_o4 : DjGlobal.Y2026.cnssAllocFamMonth = 1400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_arrete83-0207_art2.md (sha256 d586d240f0e4857c, offset 12), in force: Arrêté n° 83-0207/PR/CPS art. 2 (as record 1): 3 children under 15 of a wage earner, 3 × 12 × 1 400 = 50 400 a year: "Le taux de l’Allocation Familiale prévu à l’article 5 de la délibération n° 32/7e L du 20 Mai 1969 est fixé à mille quatre cent francs Djibouti (1.400 FD) par enfant et par mois.". Reviewed. -/
theorem anchor_DjGlobal_Y2026_cnssAllocFam2026_o4 : DjGlobal.Y2026.cnssAllocFam2026 { id := "t", year := 2026, adults := [{ wages := 1234567 }], children := [{ age := 3 }, { age := 7 }, { age := 12 }] } = 3 * 12 * 1400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_cgi_2008.txt (sha256 cb682bce315ce0ec, offset 38725), in force: CGI refonte Loi n° 42/AN/08/6ème L (journalofficiel.dj, fetched 27.11.2026); LF 2026 (Loi n° 203/AN/25/9ème L) Title II keeps the LFR 2025 measures and changes no rate here, so in force 2026; art. 56 2): 25 % of net taxable profit, fraction below 1 000 FD dropped (art. 56 1)); profit 12 345 678 -> 12 345 000 × 25 % = 3 086 250 (above the 1 % minimum of 1 000 000): "Le taux de l’impôt sur les bénéfices professionnels .est fixé à 25 % du bénéfice net imposable.". Reviewed. -/
theorem anchor_DjGlobal_citR_o4 : R4.corpTax DjGlobal.citR DjGlobal.minT { profit := 12345678, turnover := 100000000, lossesForward := 0 } 1000 = 12345000 * 25 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_cgi_2008.txt (sha256 cb682bce315ce0ec, offset 40172), in force: CGI refonte Loi n° 42/AN/08/6ème L (journalofficiel.dj, fetched 27.11.2026); LF 2026 (Loi n° 203/AN/25/9ème L) Title II keeps the LFR 2025 measures and changes no rate here, so in force 2026; art. 60: 1 % of turnover, at least 120 000 FD: "Art.60. – Le taux d’imposition applicable est fixé à 1 % du chiffre d’affaire réalisé ous TVA. En aucun cas le montant de l’impôt ne peut être inférieur à 120.000 FD.". Reviewed. -/
theorem anchor_DjGlobal_minT_o4 : DjGlobal.minT.bp = 1 * 100 ∧ DjGlobal.minT.floor = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_lf2024.txt (sha256 597ea0ff908c643f, offset 11048), in force: Loi de finances n° 64/AN/23/9ème L (budget 2024) art. 26 (CGI art. 75 al. 2: 25 %) and art. 17 (CGI art. 90L: 5 %), journalofficiel.dj fetched 27.11.2026; kept for 2026 by Loi n° 203/AN/25 Title II. Interest row (0) is not from the text and not anchored: "Art. 75 al. 2 : Le taux d’imposition applicable sur la base est fixé à 25%". Reviewed. -/
theorem anchor_DjGlobal_whtR_o4 : (DjGlobal.whtR.rules.take 3).map (·.rateBp) = [25 * 100, 25 * 100, 5 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_cgi_2008.txt (sha256 cb682bce315ce0ec, offset 91121), in force: CGI refonte Loi n° 42/AN/08/6ème L (journalofficiel.dj, fetched 27.11.2026); LF 2026 (Loi n° 203/AN/25/9ème L) Title II keeps the LFR 2025 measures and changes no rate here, so in force 2026; art. 144 bands 10/18/25 %; art. 142 as replaced by LF 2016 art. 21: 20 % abatement; titles 1 000 000 and 5 000 000: 800 000 × 10 % = 80 000; 4 000 000: 112 000 + 2 720 000 × 18 % + 160 000 × 25 % = 641 600: "de 0 à 1.120.000 FD : 10% de 1.120.001 à 3.840.000 FD : 18% au delà de 3.840.000 FD :25%". Reviewed. -/
theorem anchor_DjGlobal_cfpbTitles_o4 : (DjGlobal.cfpbTitles.run [] DjGlobal.cfpbT []).map (·.due) = [800000 * 10 / 100, 1120000 * 10 / 100 + (3840000 - 1120000) * 18 / 100 + (4000000 - 3840000) * 25 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_lf2016.txt (sha256 8f55748374f88121, offset 11928), in force: Loi de finances n° 120/AN/15/7ème L (budget 2016) art. 21 (CGI art. 142: 20 % on the total of all titles), with CGI 2008 art. 144 scale; kept 2026 (LF 2026 Title II). Total 6 000 000 less 20 % = 4 800 000: 112 000 + 489 600 + 960 000 × 25 % = 841 600, less the titles 80 000 + 641 600 = 120 000: "abattement de 20 % sur le cumul des loyers et valeurs locatives annuelles de l’ensemble des titres fonciers du contribuable en considération des frais de gestion". Reviewed. -/
theorem anchor_DjGlobal_cfpbCumul_o4 : (DjGlobal.cfpbCumul DjGlobal.cfpbT).map (·.due) = [(1120000 * 10 / 100 + (3840000 - 1120000) * 18 / 100 + (4800000 - 3840000) * 25 / 100) - 80000 - 641600] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_loi2018-005_art3.md (sha256 e5ae3f08b5d5dfce, offset 70), in force: Loi n° 2018-005/AN/18/8ème L art. 3 (CGI art. 499; JO n° 7 du 15/04/2018; law-text mirror djibouti-law); LF 2025/2026 set no new ordinary rate: 3 % of 1 000 000 = 30 000: "Sont soumises au droit de 3%, les ventes d’immeubles et de droits immobiliers de toute nature". Reviewed. -/
theorem anchor_DjGlobal_mutImm_o4 : (DjGlobal.mutImm.run [] DjGlobal.mutImmT []).map (·.due) = [1000000 * 3 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_cgi_2008.txt (sha256 cb682bce315ce0ec, offset 40172), in force: CGI refonte Loi n° 42/AN/08/6ème L (journalofficiel.dj, fetched 27.11.2026); LF 2026 (Loi n° 203/AN/25/9ème L) Title II keeps the LFR 2025 measures and changes no rate here, so in force 2026; art. 60: 1 % of turnover without VAT, at least 120 000 FD; turnover 87 654 321 -> 876 543; turnover 5 000 000 -> 120 000: "Art.60. – Le taux d’imposition applicable est fixé à 1 % du chiffre d’affaire réalisé ous TVA. En aucun cas le montant de l’impôt ne peut être inférieur à 120.000 FD.". Reviewed. -/
theorem anchor_DjGlobal_imfOf_o4 : DjGlobal.imfOf (Lean.Json.mkObj [("turnover", Lean.toJson (87654321 : Int))]) = some (87654321 * 1 / 100) ∧ DjGlobal.imfOf (Lean.Json.mkObj [("turnover", Lean.toJson (5000000 : Int))]) = some 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_decret2013-055_cnss.txt (sha256 cf37ee8df40d5ff7, offset 2554), in force: Décret n° 2013-055/PR/MTRA art. 9 table (journalofficiel.dj, version 11.4.2013; held copy owners/DJ/law, retrieved 26.11.2026); not amended by LF 2026: annual contribution by patente class 1-10: "1 à 4 300000 21000 252000 5 à 6 250000 17500 210000 7 80000 5600 67200 8 60000 4200 50400 9 50000 3500 42000 10 25000 1750 21000". Reviewed. -/
theorem anchor_DjGlobal_patenteClassContribution_o4 : (List.range 11).map (fun c => DjGlobal.patenteClassContribution (Int.ofNat c)) = [0, 252000, 252000, 252000, 252000, 210000, 210000, 67200, 50400, 42000, 21000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_cgi_2008.txt (sha256 cb682bce315ce0ec, offset 38725), in force: CGI refonte Loi n° 42/AN/08/6ème L (journalofficiel.dj, fetched 27.11.2026); LF 2026 (Loi n° 203/AN/25/9ème L) Title II keeps the LFR 2025 measures and changes no rate here, so in force 2026; art. 56: 25 %, fraction below 1 000 FD dropped: 8 831 250 -> 8 831 000 × 25 % = 2 207 750; 900 000 -> 225 000: "Le taux de l’impôt sur les bénéfices professionnels .est fixé à 25 % du bénéfice net imposable.". Reviewed. -/
theorem anchor_DjGlobal_ibpPersons_o4 : (DjGlobal.ibpPersons.run [] { id := "t", household := { id := "t", adults := [{ selfEmployment := 8831250 }, { selfEmployment := 900000 }] } } []).map (·.due) = [8831000 * 25 / 100, 900000 * 25 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_cgi_2008.txt (sha256 cb682bce315ce0ec, offset 91121), in force: CGI refonte Loi n° 42/AN/08/6ème L (journalofficiel.dj, fetched 27.11.2026); LF 2026 (Loi n° 203/AN/25/9ème L) Title II keeps the LFR 2025 measures and changes no rate here, so in force 2026; arts. 142 (20 % abatement), 144: rent 5 000 000 -> 4 000 000: 112 000 + 489 600 + 40 000 = 641 600: "de 0 à 1.120.000 FD : 10% de 1.120.001 à 3.840.000 FD : 18% au delà de 3.840.000 FD :25%". Reviewed. -/
theorem anchor_DjGlobal_cfpbRent_o4 : (DjGlobal.cfpbRent.run [] { id := "t", household := { id := "t", rentalIncome := 5000000 } } []).map (·.due) = [1120000 * 10 / 100 + (3840000 - 1120000) * 18 / 100 + (4000000 - 3840000) * 25 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_lf2024.txt (sha256 597ea0ff908c643f, offset 8313), in force: Loi de finances n° 64/AN/23 art. 17 (CGI art. 90L: 5 %), kept 2026 by Loi n° 203/AN/25 Title II; dividends 1 234 567 in 2026 -> 1 234 000 × 5 % = 61 700: "Art. 90L CGI : Le taux d’imposition applicable est fixé à 5%". Reviewed. -/
theorem anchor_DjGlobal_irvmHousehold_o4 : (DjGlobal.irvmHousehold.run [] { id := "t", year := 2026, household := { id := "t", year := 2026, dividends := 1234567 } } []).map (·.due) = [1234000 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_lf2022.txt (sha256 df2d4d4b7502ea49, offset 8251), in force: Loi de finances n° 142/AN/21 art. 16 (CGI art. 67 b): 10 %), CGI 2008 art. 66 5° (100 000 FD exempt) and art. 67 a) (1 000 FD truncation); kept 2026: 3 473 438 -> 3 473 000 × 10 % = 347 300; 100 000 -> nothing: "b) Le taux de l’impôt est fixé à 10% de la plus-value nette pour la première cession.". Reviewed. -/
theorem anchor_DjGlobal_plusValueTitres_o4 : (DjGlobal.plusValueTitres.run [] { id := "t", household := { id := "t", capitalGains := 3473438 } } []).map (·.due) = [3473000 * 10 / 100] ∧ (DjGlobal.plusValueTitres.run [] { id := "t", household := { id := "t", capitalGains := 100000 } } []).length = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_cgi_2008.txt (sha256 cb682bce315ce0ec, offset 316852), in force: CGI refonte Loi n° 42/AN/08/6ème L (journalofficiel.dj, fetched 27.11.2026); LF 2026 (Loi n° 203/AN/25/9ème L) Title II keeps the LFR 2025 measures and changes no rate here, so in force 2026; art. 491: 2 % on gifts inter vivos and transfers on death: 18 000 000 -> 360 000; 1 800 000 -> 36 000: "Art.491 .- Sont enregistrés au taux de 2 %, les donations entre vifs de biens meubles et immeubles et les droits de mutation par décès des mêmes biens.". Reviewed. -/
theorem anchor_DjGlobal_donSucc_o4 : (DjGlobal.donSucc.run [] { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 18000000, relation := .unrelated }, { kind := .inheritance, value := 1800000, relation := .child }] } []).map (·.due) = [18000000 * 2 / 100, 1800000 * 2 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_arrete2015-605_cnss_plafond_jo19-2015_20261128.txt (sha256 c49db75695b41707, offset 2780), in force: Arrêté n° 2015-605/PR/MTRA art. 1 (JO n° 19 du 15.10.2015; journalofficiel.dj, fetched 28.11.2026; copied by A25 from exchange/law/DJ + ARCHIVE_INDEX; the CNSS page cnss.dj (27.11.2026) states the same rates as current): 400 000 a month = 4 800 000 a year: "Article 1er : Les rémunérations mensuelles entrant en compte pour la détermination de l’assiette des cotisations dues à la Caisse Nationale de Sécurité Sociale, sont déplafonnées en ce qui concerne les régimes de retraites. Elles sont plafonnées à 400.000 FDJ pour les autres régimes". Reviewed. -/
theorem anchor_DjGlobal_cnssCapAnnual_a25 : DjGlobal.cnssCapAnnual = 12 * 400000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dj_decret2020-208_cnss_taux_jo15-2020_20261128.txt (sha256 04265ed4553b21e9, offset 3410), in force: Décret n° 2020-208/PR/MTRA art. 4 (JO n° 15 du 13.8.2020, in force from 11.8.2020; journalofficiel.dj, fetched 28.11.2026; copied by A25 from exchange/law/DJ + ARCHIVE_INDEX; the CNSS page cnss.dj (27.11.2026) states the same rates as current) and Arrêté n° 2015-605/PR/MTRA art. 1 (JO n° 19 du 15.10.2015; journalofficiel.dj, fetched 28.11.2026; copied by A25 from exchange/law/DJ + ARCHIVE_INDEX; the CNSS page cnss.dj (27.11.2026) states the same rates as current): employer 4 % retraite uncapped + 5.5 % family + 1.2 % accidents + 5 % soins = 11.7 % up to the cap (6 000 000 with a 4 800 000 cap): "Article 4 : Les taux applicables aux différents régimes de la Caisse Nationale de Sécurité Sociale sont arrêtés par la Caisse Nationale de Sécurité Sociale comme suit : Régime Général Régime Zone Franche Régime Indépendant Catégorie de prestation Tx Part Patronale Tx Part Salariale Total Tx Part Patronale Tx Part Salariale Total Tx Part Patronale Tx Part Salariale Total 1-Prestation familiale 5.5%". Reviewed. -/
theorem anchor_DjGlobal_cnssEmpDue_a25 : DjGlobal.cnssEmpDue 4800000 6000000 = 6000000 * 4 / 100 + 4800000 * (55 + 12 + 50) / 1000 := by decide
