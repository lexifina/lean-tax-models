import DzTax.Basic

/-!
# DzTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_jo_F2006060.txt (sha256 715c1c33035652f1, offset 54171), in force: Décret exécutif n° 06-339 du 25 septembre 2006 (JORADP 2006 n° 60) art. 1 table: worker share 1,50 + 6,75 + 0,50 + 0,25 = 9 % (no later amendment held): "Assurances sociales 12,50 % 1,50 % --- 14 % Accidents du travail et maladies 1,25 % --- --- 1,25 % professionnelles Retraite 10 % 6,75 % 0,50 % 17,25 % Assurance - chômage 1% 0,50 % --- 1,50 % Retraite anticipée 0,25 % 0,25 % --- 0,50 % Total 25 % 9%". Reviewed. -/
theorem anchor_DzTax_cnasWorkerBp : DzTax.cnasWorkerBp = 9 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 100792), in force: CIDTA art. 104 I, DGI édition 2023 (law/dgi_cidta_2023_fr.pdf, text layer law/dz_dgi_cidta_2023_fr_a22.txt + ARCHIVE_INDEX); LF 2025 art. 8 and LF 2026 art. 11 (Journal officiel texts from Global law algeria-law@20cd0e2, law/dz_lf2025_art-008_gl / dz_lf2026_art-011_gl_20261212.md) rewrite art. 104 with I "sans changement"; LF 2024 (loi 23-22) and LFR 2023 (loi 23-15) do not amend art. 104 I; so in force for 2026: barème 0 % to 240.000 DA, 23 % to 480.000, 27 % to 960.000, 30 % to 1.920.000, 33 % to 3.840.000, 35 % above: "FRACTION DU REVENU IMPOSABLE EN DINARS TAUX D’IMPOSITION N‘excédant pas 240.000 DA 0% de 240.001 DA à 480.000 DA 23% de 480.001 DA à 960.000 DA 27% de 960.001 DA à 1.920.000 DA 30% de 1.920.001 DA à 3.840.000 DA 33% Supérieure à 3.840.000 DA 35%". Reviewed. -/
theorem anchor_DzTax_sched_a22 : DzTax.sched = TaxKernel.Schedule.ofList [(0, 0), (240000, 23 * 100), (480000, 27 * 100), (960000, 30 * 100), (1920000, 33 * 100), (3840000, 35 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 122466), in force: CIDTA (DGI edition 2023, French); law-text mirror search of LF 2023, 2024, 2025 and 2026 found no amendment of art. 42 / 85 (LF 2022 art. 28 for the 25 % abatement), taken as in force 2026: "Les loyers bruts annuels dont le montant est inférieur ou égal à 1.800.000 DA, sont soumis à une imposition libératoire au taux de : - 7%, calculé sur le montant des loyers bruts, pour les revenus provenant de la location à usage d‘habitation". Reviewed. -/
theorem anchor_DzTax_rentIRG_o7 : DzTax.rentIRG 1234567 = 1234567 * 7 / 100 ∧ DzTax.rentIRG 2400000 = DzTax.sched.tax TaxKernel.Rule.unitDown (2400000 - 2400000 * 25 / 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_lf2025_art-008_gl_20261212.md (sha256 45668e58dc6f2df0, offset 1512), in force: Loi de finances 2025, art. 8 (CIDTA art. 104 II.5(b)); LF 2026 art. 11 leaves II.5 unchanged; in force 2025 and 2026: "donnent lieu à une imposition au taux de 15%, libératoire d’impôt sur le revenu global. Un taux réduit fixé à 5% est applicable si le contribuable prend l’engagement de réinvestir". Reviewed. -/
theorem anchor_DzTax_shareGainIRG_o7 : DzTax.shareGainIRG false 1234567 = 1234567 * 15 / 100 ∧ DzTax.shareGainIRG true 1234567 = 1234567 * 5 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 123726), in force: CIDTA (DGI edition 2023, French); law-text mirror search of LF 2023, 2024, 2025 and 2026 found no amendment of art. 104 II.3.a, taken as in force 2026; worked: 100 000/month: 20000*23%+40000*27%+20000*30% = 21400, abatement capped 1500; 45 000: 4600+1350 = 5950 - 1500: "Ces revenus bénéficient d‘un abattement proportionnel sur l‘impôt global égal à 40%. Cet abattement ne peut être inférieur à 12.000DA /an ou supérieur à 18.000DA/ an (soit entre 1000 et 1.500DA /mois).". Reviewed. -/
theorem anchor_DzTax_afterFirst_o7 : DzTax.afterFirst 100000 = 21400 - 1500 ∧ DzTax.afterFirst 45000 = 4450 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 52896), in force: CIDTA (DGI edition 2023, French); law-text mirror search of LF 2023, 2024, 2025 and 2026 found no amendment of art. 104 II.3.a, taken as in force 2026: "Bénéficient d‘une exonération totale de l‘IRG, les revenus qui n‘excèdent pas 30.000 dinars.". Reviewed. -/
theorem anchor_DzTax_monthlyIRG_o7 : DzTax.monthlyIRG false 30000 = 0 ∧ DzTax.monthlyIRG false 100000 = 21400 - 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 124220), in force: CIDTA (DGI edition 2023, French); law-text mirror search of LF 2023, 2024, 2025 and 2026 found no amendment of art. 104 II.3.a, taken as in force 2026; worked: 32 000/month: 12000*23% = 2760, abatement 1104, 1656*137/51 - 27925/8 = 957.9 -> 957; tested through wageIRG (the def is private): "IRG = IRG (selon le premier abattement) * (137/51) – (27 925/8)". Reviewed. -/
theorem anchor_DzTax_supplementaryWageMonth_o7 : DzTax.wageIRG 384000 = 12 * 957 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_lf2025_art-029_gl_20261213.md (sha256 c4ec35847fb2b5e6, offset 166), in force: Loi de finances 2025 art. 29 (CIDTA art. 365 bis); 8 000 000 DA ceiling LF 2025 art. 22 (art. 282 ter); 5 %/12 % CIDTA art. 282 sexies, LF 2024 art. 18 'sans changement'; in force 2026: "Le montant dû au titre de l’impôt forfaitaire unique ne peut être inférieur, pour chaque exercice et quel que soit le chiffre d’affaires imposable, à 30.000 DA.". Reviewed. -/
def anchorDzIfuH (k : String) (t : Int) : TaxKernel.HouseholdLine := { id := "h", raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessActivity", Lean.Json.mkObj [("regime", "standardIFU"), ("active", true), ("eligible", true), ("kind", Lean.Json.str k), ("turnover", t)])]])] }
theorem anchor_DzTax_standardIFU_o7 : (DzTax.standardIFU (anchorDzIfuH "goods" 7654321) 0).map (·.due) = some (7654321 * 5 / 100) ∧ (DzTax.standardIFU (anchorDzIfuH "services" 7654321) 0).map (·.due) = some (7654321 * 12 / 100) ∧ (DzTax.standardIFU (anchorDzIfuH "goods" 123456) 0).map (·.due) = some 30000 ∧ (DzTax.standardIFU (anchorDzIfuH "goods" 8000001) 0).map (·.due) = none := by decide
