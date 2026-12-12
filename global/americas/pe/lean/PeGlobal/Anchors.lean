import PeGlobal.Corporate
import PeGlobal.SharedWiring
import PeGlobal.Y2026.Transfers

/-!
# PeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sunat_uit_20261211.txt (sha256 cd8dd4e91507e1ac, offset 216), in force: UIT 2026 = S/ 5,500 under D.S. N° 301-2025-EF, as listed by SUNAT (official tax administration page Valores de la UIT, fetched 11.12.2026): "| 2026 | 5,500 | D.S. N° 301-2025-EF". Reviewed. -/
theorem anchor_PeGlobal_Y2026_Transfers_uit26 : PeGlobal.Y2026.Transfers.uit26 = 5500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sunat_uit_20261211.txt (sha256 cd8dd4e91507e1ac, offset 216), in force: UIT 2026 S/ 5,500 (D.S. 301-2025-EF) and 2025 S/ 5,350 (D.S. 260-2024-EF), SUNAT Valores de la UIT: "| 2026 | 5,500 | D.S. N° 301-2025-EF | | 2025 | 5,350 | D.S. N° 260-2024-EF". Reviewed. -/
theorem anchor_PeGlobal_SharedWiring_uitOf : PeGlobal.SharedWiring.uitOf 2026 = 5500 ∧ PeGlobal.SharedWiring.uitOf 2025 = 5350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capvii.txt (sha256 f341a5dd99eab7fa, offset 11963), in force: TUO de la Ley del Impuesto a la Renta (D.S. 179-2004-EF) art. 55 first paragraph as amended by D.Leg. 1261 (from 1.1.2017), SUNAT consolidated chapter VII: "se determinará aplicando la tasa de veintinueve coma cincuenta por ciento (29,50%) sobre su renta neta.". Reviewed. -/
theorem anchor_PeGlobal_Corporate_regime : PeGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat 2950 := by decide
