import GwTax.Basic

/-!
# GwTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gw_lei1_2022_art12_page05_ocr.txt (sha256 e4da2cd9131bc048, offset 1721), in force: Lei 1/2022 (OGE 2022) art. 12 amending Código do Imposto Profissional art. 27(1), monthly table, effective 1 Jan 2022 (art. 65); OGE 2026 art. 14 adds only CIP art. 27-A, table unchanged for 2026. OCR reads 4.100.001/4.500.000 for 1.100.001/1.500.000 (contiguity with 1.100.000 and the >1.500.00 row): "0 41.667 0 500.004 1% 0 0 41.668 83.333 500.016 999.996 6% 2.083 24.996 83.334 208.333 4.000.008 2.499.996 | 8% 3.750 45.000 208.334 300.000 2.500.008 3.600.000 | 10% 7.917 95.004 300.001 400.500 3.600.012 4.806.000 | 12% 13.917 167.004 400.501 750.000 4.806.012 9.000.000 | 14% 21.927 263.124 750.001 1.100.000 9.000.012 43.200.000} 16% 36.927 443.124 4.100.001 4.500.000 43.200.012 | 18.000.000} 18". Reviewed.B. -/
theorem anchor_GwTax_ipRows_o7b : GwTax.ipRows = [⟨0, 100, 0⟩, ⟨41668, 600, 2083⟩, ⟨83334, 800, 3750⟩, ⟨208334, 1000, 7917⟩, ⟨300001, 1200, 13917⟩, ⟨400501, 1400, 21927⟩, ⟨750001, 1600, 36927⟩, ⟨1100001, 1800, 58927⟩, ⟨1500001, 2000, 88927⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gw_lei1_2022_art12_page05_ocr.txt (sha256 e4da2cd9131bc048, offset 1721), in force: Lei 1/2022 (OGE 2022) art. 12 amending Código do Imposto Profissional art. 27(1), monthly table, effective 1 Jan 2022 (art. 65); OGE 2026 art. 14 adds only CIP art. 27-A, table unchanged for 2026. OCR reads 4.100.001/4.500.000 for 1.100.001/1.500.000 (contiguity with 1.100.000 and the >1.500.00 row); marginal reading of the same bands (art. 27(3)/28): "0 41.667 0 500.004 1% 0 0 41.668 83.333 500.016 999.996 6% 2.083 24.996 83.334 208.333 4.000.008 2.499.996 | 8% 3.750 45.000 208.334 300.000 2.500.008 3.600.000 | 10% 7.917 95.004 300.001 400.500 3.600.012 4.806.000 | 12% 13.917 167.004 400.501 750.000 4.806.012 9.000.000 | 14% 21.927 263.124 750.001 1.100.000 9.000.012 43.200.000} 16% 36.927 443.124 4.100.001 4.500.000 43.200.012 | 18.000.000} 18". Reviewed.B. -/
theorem anchor_GwTax_ipMarginal_o7b : GwTax.ipMarginal = TaxKernel.Schedule.ofList [(0, 100), (41667, 600), (83333, 800), (208333, 1000), (300000, 1200), (400500, 1400), (750000, 1600), (1100000, 1800), (1500000, 2000)] := by decide
