import GaGlobal.Consumption
import GaGlobal.Corporate
import GaGlobal.Y2026.Families
import GaGlobal.Y2026.PitLine

/-!
# GaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ga_lfr2026_loi002-2026_jo123bis_20261128.txt (sha256 10f435aa91b8850a, offset 12316), in force: 2026: "Article 221 nouveau : Les taux de TVA sont les suivants : 1) Taux normal : 18% applicable à toutes opérations taxables à l’exclusion des opérations soumises au taux réduit de 10%, de 5%, de 3% ou de 0%.". Reviewed. -/
-- provenance: statute (LFR 2026 (loi 002/2026) art. 221 nouveau CGI: "Taux normal : 18% ... taux réduit de 10%, de 5%"; the 3 % rate is handled in Y2026 tva26, not in this base record)
theorem anchor_GaGlobal_tva_o5 : GaGlobal.tva.standard = 1800 ∧ GaGlobal.tva.reduced = 1000 ∧ GaGlobal.tva.reduced2 = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ga_cgi2025_dgi_20261128.txt (sha256 dd517833558e73b8, offset 72316), in force: 2026: "ne peut être inférieur à l’impôt minimum forfaitaire qui résulterait de l’application du taux de 1 % à la base de référence telle que définie à l’article 25 ci-dessous ou à la somme de 500.000 FCFA correspondant au minimum de perception.". Reviewed. -/
-- provenance: statute (CGI 2025 art. 24 (L.F.2024, L.F.2025), not amended by LF 2026 or LFR 2026 (no art. 24 CGI amendment in either text): "taux de 1 % ... 500.000 FCFA correspondant au minimum de perception")
theorem anchor_GaGlobal_imf_o5 : GaGlobal.imf.bp = 100 ∧ GaGlobal.imf.floor = 500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ga_cgi2025_dgi_20261128.txt (sha256 dd517833558e73b8, offset 206453), in force: 2026: "Le taux de la retenue à la source est fixé à 25 % du montant brut des sommes versées hors taxe sur le chiffre d’affaires.". Reviewed. -/
-- provenance: statute (CGI 2025 art. 109 "prélèvement libératoire dont le taux est fixé à 20 %" and al. 2 non-domiciled interest "20 %"; art. 116 legal persons "20 %"; art. 206 "25 % du montant brut"; none amended by LF 2026 / LFR 2026)
theorem anchor_GaGlobal_retenues_o5 : (GaGlobal.retenues.rules.map (·.rateBp)) = [2000, 2000, 2500, 2500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ga_decret0487-pr-masi_2025-12-18_jo96bis_20261128.txt (sha256 7efcbd2deb696162, offset 2536), in force: Décret n° 0487/PR/MASI du 18.12.2025 fixant les taux, l'assiette et le plafond des salaires soumis à cotisations (journal-officiel.ga, JO 96 bis, fetched 28.11.2026; copied by A25 from exchange/law/GA + ARCHIVE_INDEX) art. 2: prestations familiales et maternité 5 %, accidents du travail 2 %, vieillesse 16 % of which 11 % employer; art. 4: ceiling 1 500 000 a month (fixture: payroll 36 000 000, one employee: 18 % of 12 x 1 500 000): "Article 2 : Les assujettis prévus par les dispositions de l'article 3 de la loi n°037/2023 du 17 juillet 2023 susmentionnée sont soumis au taux de cotisation fixé ainsi qu'il suit : -Prestations familiales et prestations de maternité : 5% -Accident de travail et maladies professionnelles : 2% -Assurance vieillesse, invalidité et décès: 16%, soit 11% part employeur et 5% part travailleur. Article 3". Reviewed. -/
theorem anchor_GaGlobal_Y2026_cnss26_a25 : ((GaGlobal.Y2026.cnss26.run [] GaGlobal.Y2026.fnhT26 []).map (·.due)) = [12 * 1500000 * (5 + 2 + 11) / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ga_decret0487-pr-masi_2025-12-18_jo96bis_20261128.txt (sha256 7efcbd2deb696162, offset 2536), in force: Décret n° 0487/PR/MASI du 18.12.2025 fixant les taux, l'assiette et le plafond des salaires soumis à cotisations (journal-officiel.ga, JO 96 bis, fetched 28.11.2026; copied by A25 from exchange/law/GA + ARCHIVE_INDEX) art. 2: 5 % part travailleur: "Article 2 : Les assujettis prévus par les dispositions de l'article 3 de la loi n°037/2023 du 17 juillet 2023 susmentionnée sont soumis au taux de cotisation fixé ainsi qu'il suit : -Prestations familiales et prestations de maternité : 5% -Accident de travail et maladies professionnelles : 2% -Assurance vieillesse, invalidité et décès: 16%, soit 11% part employeur et 5% part travailleur". Reviewed. -/
theorem anchor_GaGlobal_Y2026_Pit_cnssEmpRate_a25 : GaGlobal.Y2026.Pit.cnssEmpRate = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ga_decret0487-pr-masi_2025-12-18_jo96bis_20261128.txt (sha256 7efcbd2deb696162, offset 3571), in force: Décret n° 0487/PR/MASI du 18.12.2025 fixant les taux, l'assiette et le plafond des salaires soumis à cotisations (journal-officiel.ga, JO 96 bis, fetched 28.11.2026; copied by A25 from exchange/law/GA + ARCHIVE_INDEX) art. 4: "Article 4 : Le plafond des salaires soumis à cotisation est fixé à 1.500.000 francs CFA par mois". Reviewed. -/
theorem anchor_GaGlobal_Y2026_Pit_cnssCapMonth_a25 : GaGlobal.Y2026.Pit.cnssCapMonth = 1500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ga_lf2026_loi041-2025_jo_20261128.txt (sha256 96101999d8088e1e, offset 15773), in force: Loi n° 041/2025 du 30.12.2025 portant loi de finances pour 2026 (journal-officiel.ga, fetched 28.11.2026; copied by A25 from exchange/law/GA + ARCHIVE_INDEX), CGI art. 250 nouveau: bières locales 22 % + 40 FCFA par litre, bières d'importation 25 % + 200 FCFA par litre (beer rows only): "Article 250 nouveau : les droits d’accises sont fixés comme suit : Produits Taux ad valorem Taxe spécifique Bières locales et boissons maltées locales 22% 40 FCFA par litre Bières d’importation et boissons maltées d’importation 25% 200 FCFA par litre". Reviewed. -/
theorem anchor_GaGlobal_Y2026_accLF26_beer_a25 : ((GaGlobal.Y2026.accLF26.filter (fun e => e.good == .beer)).map (fun e => (e.imported, e.advBp, e.perUnitNum))) = ([(some false, 22 * 100, 40), (some true, 25 * 100, 200)] : List (Option Bool × Int × Int)) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ga_lfr2026_loi002-2026_jo123bis_20261128.txt (sha256 10f435aa91b8850a, offset 20980), in force: Loi n° 002/2026 du 17.7.2026 portant loi de finances rectificative 2026 (JO 123 bis du 17.7.2026, journal-officiel.ga; copied by A25 from exchange/law/GA + ARCHIVE_INDEX), CGI art. 250 nouveau: bières locales 22 % + 120 FCFA par litre, vins d'importation 32 % + 1 750 FCFA par litre (local beer and imported wine rows; imported beer keeps the LF 2026 row): "Article 250 nouveau : Produits Taux ad valorem Taxe spécifique Bières locales et boissons maltées locales 22% 120 FCFA par litre Vins d’importation 32 % 1750 FCFA par litre". Reviewed. -/
theorem anchor_GaGlobal_Y2026_accLFR26_a25 : ((GaGlobal.Y2026.accLFR26.filter (fun e => e.good == .beer && e.imported == some false)).map (fun e => (e.advBp, e.perUnitNum))) = ([(22 * 100, 120)] : List (Int × Int)) ∧ ((GaGlobal.Y2026.accLFR26.filter (fun e => e.good == .wine && e.imported == some true)).map (fun e => (e.advBp, e.perUnitNum))) = ([(32 * 100, 1750)] : List (Int × Int)) := by decide
