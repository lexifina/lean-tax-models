import DzGlobal.Capital
import DzGlobal.Consumption
import DzGlobal.Corporate
import DzGlobal.Property
import DzGlobal.Transfers
import DzGlobal.Wealth

/-!
# DzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 174075), in force: CIDTA art. 150-1), DGI édition 2023 (law/dz_dgi_cidta_2023_fr_a22.txt + ARCHIVE_INDEX); not amended by LFR 2023, LF 2024, LF 2025 or LF 2026 (Global law algeria-law@20cd0e2: those laws amend only art. 150 bis, tobacco), so in force for 2026: 19 % production of goods, 23 % building, public works, hydraulics, tourism and spas, 26 % other activities: "Le taux de l‘impôt sur les bénéfices des sociétés est fixé à : - 19%, pour les activités de production de biens ; - 23%, pour les activités de bâtiment, de travaux publics et d‘hydraulique ainsi que les activités touristiques et thermales à l‘exclusion des agences de voyages ; - 26%, pour les autres activités.". Reviewed. -/
theorem anchor_DzGlobal_ibsRate_a22 : DzGlobal.ibsRate { (default : TaxKernel.Global.Company) with flags := ["production"] } = 19 * 100 ∧ DzGlobal.ibsRate { (default : TaxKernel.Global.Company) with flags := ["construction"] } = 23 * 100 ∧ DzGlobal.ibsRate { (default : TaxKernel.Global.Company) with flags := ["tourism"] } = 23 * 100 ∧ DzGlobal.ibsRate (default : TaxKernel.Global.Company) = 26 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_lf2026_art-053_gl_20261212.md (sha256 9a01ba7c9bf35f7c, offset 128), in force: Loi n° 25-17 (LF 2026) art. 53 rewriting CTCA art. 23 (Journal officiel n° 88 of 2025-12-31, Global law algeria-law@20cd0e2; law/dz_lf2026_art-053_gl_20261212.md + ARCHIVE_INDEX): taux réduit 9 %; the standard rate (CTCA art. 21) and the class mapping not anchored here: "« Art. 23. — Le taux réduit de la taxe sur la valeur ajoutée est fixé à 9%.". Reviewed. -/
theorem anchor_DzGlobal_tva_a22 : DzGlobal.tva.reduced = 9 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 314381), in force: CIDTA (DGI edition 2023, French); law-text mirror search of LF 2023, 2024, 2025 and 2026 found no amendment of art. 257 and art. 261-b (3 %; LF 2024 art. 20 amended only the 10 % rate), taken as in force 2026: "Immeubles ou parties d‘immeubles à usage d‘habitation 520 DA Locaux commerciaux et industriels 1038 DA". Reviewed. -/
theorem anchor_DzGlobal_tfRateC_o7 : DzGlobal.tfRateC true = 520 * 3 ∧ DzGlobal.tfRateC false = 1038 * 3 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 351139), in force: CIDTA (DGI edition 2023, French); law-text mirror search of LF 2023, 2024, 2025 and 2026 found no amendment of art. 281 nonies, taken as in force 2026: "Inférieure à 100.000.000 DA 0% de 100.000.000 à 150.000.000 DA 0.15% de 150.000.001 à 250.000.000 DA 0.25% de 250.000.001 à 350.000.000 DA 0.35% de 350.000.001 à 450.000.000 DA 0.5% supérieure à 450.000.000 DA 1%". Reviewed. -/
theorem anchor_DzGlobal_ifScale_o7 : DzGlobal.ifScale = TaxKernel.Schedule.ofList [(0,0),(100000000,15),(150000000,25),(250000000,35),(350000000,50),(450000000,100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_lf2025_art-037_gl_20261213.md (sha256 cc9b2ffb265eb894, offset 207), in force: Loi de finances 2025 art. 37 (CENR art. 231, donations); in force 2025 and 2026: "au taux de 5%.". Reviewed. -/
theorem anchor_DzGlobal_giftRate_o7 : DzGlobal.giftRate .unrelated = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cenr_2023_fr.txt (sha256 2da4990aefe10aeb, offset 65329), in force: CENR (DGI edition 2023, French) art. 236; mirror LF 2023-2026 shows no amendment of art. 236; taken as in force 2026 (3 % for ascendants, descendants and spouses, same article): "Les droits de mutation par décès sont perçus aux taux de 5 % pour la part nette revenant à chaque ayant droit.". Reviewed. -/
theorem anchor_DzGlobal_inheritanceRate_o7 : DzGlobal.inheritanceRate .sibling = 5 * 100 ∧ DzGlobal.inheritanceRate .child = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cenr_2023_fr.txt (sha256 2da4990aefe10aeb, offset 36170), in force: CENR (DGI edition 2023, French) art. 37; mirror LF 2023-2026 shows no amendment; taken as in force 2026: "L’actif de succession est déterminé en appliquant un abattement de 50.000 DA.". Reviewed. -/
theorem anchor_DzGlobal_inheritanceBase_o7 : DzGlobal.inheritanceBase { kind := .inheritance, value := 1234567, relation := .sibling } = 1234567 - 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 0), in force: CIDTA (DGI edition 2023, French); law-text mirror search of LF 2023, 2024, 2025 and 2026 found no amendment of art. 79, taken as in force 2026 (5 % a year from the third year); 60 months = 5 years -> 3*5 %: "à compter de la troisième (03) année de la date d‗entrée en possession du bien cédé, et ce, dans la limite de 50%.". Reviewed. -/
theorem anchor_DzGlobal_dzAbatementBp_o7 : DzGlobal.dzAbatementBp 60 = 3 * 500 ∧ DzGlobal.dzAbatementBp 600 = 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 128057), in force: CIDTA (DGI edition 2023, French); law-text mirror search of LF 2023, 2024, 2025 and 2026 found no amendment of art. 77 / 104 (15 %, 50 % reduction; LF 2025 art. 8 widened the 50 % to collective or individual dwellings), taken as in force 2026: "sont soumises à l‘impôt sur le revenu global au taux de 15%, libératoire d‘impôt. Bénéficient d‘une réduction d‘impôt de 50%". Reviewed. -/
theorem anchor_DzGlobal_dzPropertyTax_o7 : DzGlobal.dzPropertyTax { id := "g", household := { id := "g" } } { kind := .realEstate, proceeds := 0, cost := 0 } 1234567 = 1234567 * 15 / 100 ∧ DzGlobal.dzPropertyTax { id := "g", household := { id := "g" } } { kind := .realEstate, proceeds := 0, cost := 0, mainHome := true } 1234567 = 1234567 * 15 / 100 / 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_dgi_cidta_2023_fr_a22.txt (sha256 c3df513f7b75a456, offset 0), in force: CIDTA (DGI edition 2023, French); law-text mirror search of LF 2023, 2024, 2025 and 2026 found no amendment of arts. 150-2 and 104 II/III (15 %, 10 %, 24 %); LF 2026 art. 11 changed only the resident dividend rate of art. 104 II.4.a, taken as in force 2026: "- 30%, pour : * les sommes perçues par les entreprises étrangères n‘ayant pas en Algérie d‘installation professionnelle permanente dans le cadre de marchés de prestations de service". Reviewed. -/
theorem anchor_DzGlobal_dzWht_o7 : DzGlobal.dzWht.rules.map (·.rateBp) = [15*100,10*100,30*100,30*100,15*100,10*100,24*100,24*100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dz_lf2026_art-040_gl_20261213.md (sha256 8e5ea1030e126ae8, offset 251), in force: Loi de finances 2026 art. 40 (CENR art. 252); in force 2026: "à un droit de 5%.". Reviewed. -/
theorem anchor_DzGlobal_mutation_o7 : DzGlobal.mutation.amount { kind := .home, price := 12345678 } = 12345678 * 5 / 100 := by decide
