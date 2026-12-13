import AoGlobal.Consumption
import AoGlobal.Corporate
import AoGlobal.Y2026.Families
import AoGlobal.Y2026.Pit

/-!
# AoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei14_25_oge2026_20261213.txt (sha256 e9fa71cefe9057e9, offset 45404), in force: Lei 14/25 (OGE 2026), in force 1 Jan 2026 (art. 43): "25,00% 24,50% 24,00% 23,00% 22,00% 21,00% 20,00% 19,00% 18,00% 16,00%". Reviewed.B. -/
-- provenance: statute (Lei 14/25 Anexo I: rates 16-25 % of the excess = bp; Parcela Fixa column 12 500 ... 2 342 250 Kz read in the same snippet)
theorem anchor_O2B_AoGlobal_Y2026_Pit_table : AoGlobal.Y2026.Pit.table.map (·.rate) = [0, 1600, 1800, 1900, 2000, 2100, 2200, 2300, 2400, 2450, 2500] ∧ AoGlobal.Y2026.Pit.table.map (·.fixed) = [0, 12500, 31250, 49250, 87250, 187250, 292250, 402250, 517250, 1117250, 2342250] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei14_25_oge2026_20261213.txt (sha256 e9fa71cefe9057e9, offset 45008), in force: Lei 14/25 (OGE 2026), in force 1 Jan 2026 (art. 43): "10 000 000 5 000 000 2 500 000 2 000 000 1 500 000 1 000 000 500 000 300 000 200 000 150 000". Reviewed.B. -/
-- provenance: statute (Lei 14/25 Anexo I: bracket limits 150 000 ... 10 000 000 Kz; each row starts 1 Kz above the limit, excess measured from the limit)
theorem anchor_O2B_AoGlobal_Y2026_Pit_table_base : AoGlobal.Y2026.Pit.table.map (·.base) = [0, 150000, 200000, 300000, 500000, 1000000, 1500000, 2000000, 2500000, 5000000, 10000000] ∧ AoGlobal.Y2026.Pit.table.map (·.lo) = [0, 150001, 200001, 300001, 500001, 1000001, 1500001, 2000001, 2500001, 5000001, 10000001] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei14_25_oge2026_20261213.txt (sha256 e9fa71cefe9057e9, offset 28673), in force: Lei 14/25 (OGE 2026), in force 1 Jan 2026 (art. 43): "Estão isentos de IRT os rendimentos auferidos até ao limite de Kz: 150 000,00". Reviewed.B. -/
-- provenance: statute (Lei 14/25 art. 21: exempt up to Kz 150 000 a month)
theorem anchor_O2B_AoGlobal_Y2026_Pit_exempt : AoGlobal.Y2026.Pit.monthTax 150000 = 0 ∧ AoGlobal.Y2026.Pit.monthTax 150001 = 12500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei14_23_civa_ocr_20261213.txt (sha256 05faf4cacbea8cc3, offset 11371), in force: Código do IVA as republished by Lei 14/23, in force from 2024; no later amendment of art. 19 found, so in force 2026: "a) 14%, como taxa geral". Reviewed.B. -/
-- provenance: statute (CIVA art. 19 n.º 1 a): 14 % general = 1400 bp)
theorem anchor_O2B_AoGlobal_vatX : AoGlobal.vatX.standard = 1400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei14_23_civa_ocr_20261213.txt (sha256 05faf4cacbea8cc3, offset 11582), in force: Código do IVA as republished by Lei 14/23, in force from 2024; no later amendment of art. 19 found, so in force 2026: "c) 7% para as prestações de serviços de hotelaria e restauração". Reviewed.B. -/
-- provenance: statute (CIVA art. 19 n.º 1 c): 7 % hotel and restaurant services = 700 bp)
theorem anchor_O2B_AoGlobal_vatX_reduced : AoGlobal.vatX.reduced = 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei14_25_oge2026_20261213.txt (sha256 e9fa71cefe9057e9, offset 171860), in force: Lei 14/25 (OGE 2026), in force 1 Jan 2026 (art. 43): "2208.30.00 - Uísques 25". Reviewed.B. -/
-- provenance: statute (Lei 14/25 Anexo IV: 22.08 spirits 25 % for 2026)
theorem anchor_O2B_AoGlobal_Y2026_accises26_spirits : (AoGlobal.Y2026.accises26.map (·.advBp))[3]? = some 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei14_25_oge2026_20261213.txt (sha256 e9fa71cefe9057e9, offset 172446), in force: Lei 14/25 (OGE 2026), in force 1 Jan 2026 (art. 43): "2402.20.00 - Cigarros que contenham tabaco 50". Reviewed.B. -/
-- provenance: statute (Lei 14/25 Anexo IV: 2402.20.00 cigarettes 50 % for 2026)
theorem anchor_O2B_AoGlobal_Y2026_accises26_cig : (AoGlobal.Y2026.accises26.map (·.advBp))[4]? = some 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei14_25_oge2026_20261213.txt (sha256 e9fa71cefe9057e9, offset 34615), in force: Lei 14/25 (OGE 2026), in force 1 Jan 2026 (art. 43): "cujo valor seja de até Kz: 40 000 000,00". Reviewed.B. -/
-- provenance: statute (Lei 14/25 art. 27: home transfers exempt up to Kz 40 000 000; 50 % of the 2 % CIP rate (= 100 bp) above, to Kz 100 000 000)
theorem anchor_O2B_AoGlobal_Y2026_predialBp26 : AoGlobal.Y2026.predialBp26 .home 40000000 = 0 ∧ AoGlobal.Y2026.predialBp26 .home 40000001 = 100 ∧ AoGlobal.Y2026.predialBp26 .home 100000000 = 100 ∧ AoGlobal.Y2026.predialBp26 .home 100000001 = 200 ∧ AoGlobal.Y2026.predialBp26 .realEstate 1 = 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei14_25_oge2026_20261213.txt (sha256 e9fa71cefe9057e9, offset 34863), in force: Lei 14/25 (OGE 2026), in force 1 Jan 2026 (art. 43): "até ao limite de Kz: 100 000 000,00". Reviewed.B. -/
-- provenance: statute (Lei 14/25 art. 27: the 50 % reduction applies up to Kz 100 000 000)
theorem anchor_O2B_AoGlobal_Y2026_predialBp26_cap : AoGlobal.Y2026.predialBp26 .home 100000000 = 100 ∧ AoGlobal.Y2026.predialBp26 .home 100000001 = 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei26_20_cii_ocr_20261213.txt (sha256 57e2555ffafab554, offset 24122), in force: Código do Imposto Industrial as amended by Lei 26/20 (20 Jul 2020); rates unchanged by Lei 14/25, in force 2026: "1. A taxa geral do Imposto Industrial é de 25%.". Reviewed.B. -/
-- provenance: statute (CII art. 64 n.º 1 (Lei 26/20): 25 % general; 25 % of 1 234 567 = 308 641.75, floor 308 641)
theorem anchor_O2B_AoGlobal_citR : R4.corpTax AoGlobal.citR AoGlobal.minT { profit := 1234567, turnover := 100000000, lossesForward := 0 } 1 = 308641 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei26_20_cii_ocr_20261213.txt (sha256 57e2555ffafab554, offset 24646), in force: Código do Imposto Industrial as amended by Lei 26/20 (20 Jul 2020); rates unchanged by Lei 14/25, in force 2026: "aplica-se a taxa única de 35%". Reviewed.B. -/
-- provenance: statute (CII (Lei 26/20): 35 % single rate; 35 % of 1 234 567 = 432 098.45, floor 432 098)
theorem anchor_O2B_AoGlobal_citS0 : R4.corpTax AoGlobal.citS0 AoGlobal.minS0 { profit := 1234567, turnover := 100000000, lossesForward := 0 } 1 = 432098 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei27_22_cii_ocr_20261213.txt (sha256 96aa5d50adedc54b, offset 8218), in force: CII art. 73(1) as replaced by Lei 27/22 (22 Aug 2022), effective 1 Jan 2023, in force 2026: "incide o imposto à taxa de 6,5%". Reviewed.B. -/
-- provenance: statute (CII art. 73 n.º 1 as replaced by Lei 27/22: 6,5 % = 650 bp)
theorem anchor_O2B_AoGlobal_whtR : (AoGlobal.whtR.rules.map (·.rateBp)).head? = some 650 := by decide
