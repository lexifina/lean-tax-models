import HnTax.Basic

/-!
# HnTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hn_lisr_dl25_consolidado_sar07-2025_sar_20261127.txt (sha256 9696d2623859bf39, offset 28278), in force: Ley del Impuesto sobre la Renta (Decreto-Ley 25), Texto Consolidado SAR "actualizado hasta el Acuerdo SAR No.07-2025" (22.1.2025), the consolidation sar.gob.hn still publishes (fetched 27.11.2026; copied by A25 from exchange/law/HN + ARCHIVE_INDEX) art. 13 a): L. 40,000.00 without receipts: "13 a) La suma anual hasta de CUARENTA MIL LEMPIRAS (L.40,000.00) por gastos educativos y por honorarios pagados a médicos, bacteriólogos, dentistas, hospitales, medicinas y otros profesionales residentes en el país por los servicios prestados al contribuyente o sus dependientes, sin necesidad de presentar comprobante alguno. En el caso de las personas mayores de sesenta y cinco (65) años, la suma ". Reviewed. -/
theorem anchor_HnTax_art13Deduction_a25 : HnTax.art13Deduction = 40000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hn_lisr_dl25_consolidado_sar07-2025_sar_20261127.txt (sha256 9696d2623859bf39, offset 28278), in force: Ley del Impuesto sobre la Renta (Decreto-Ley 25), Texto Consolidado SAR "actualizado hasta el Acuerdo SAR No.07-2025" (22.1.2025), the consolidation sar.gob.hn still publishes (fetched 27.11.2026; copied by A25 from exchange/law/HN + ARCHIVE_INDEX) art. 13 a): L 80,000.00 for persons over 65: "13 a) La suma anual hasta de CUARENTA MIL LEMPIRAS (L.40,000.00) por gastos educativos y por honorarios pagados a médicos, bacteriólogos, dentistas, hospitales, medicinas y otros profesionales residentes en el país por los servicios prestados al contribuyente o sus dependientes, sin necesidad de presentar comprobante alguno. En el caso de las personas mayores de sesenta y cinco (65) años, la suma ". Reviewed. -/
theorem anchor_HnTax_art13DeductionOver65_a25 : HnTax.art13DeductionOver65 = 80000 := by decide
