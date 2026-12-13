import UyGlobal.Social
import UyGlobal.Y2026.Pit.Basic

/-!
# UyGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_tasas_fonasa_10314.txt (sha256 d8a9b2c4a01ef6f8, offset 5814), in force: Banco de Previsión Social, Tasas Fonasa (bps.gub.uy page 10314, Ley 18.211 arts. 61 and 66): personal 3 % up to 2,5 BPC (+2 % spouse), above 2,5 BPC 4,5 % without and 6 % with children (+2 % spouse: 6,5 / 8 %); employer 5 %: "los aportes patronales con una tasa del 5 %". Reviewed. -/
theorem anchor_UyGlobal_Social_fonasa : UyGlobal.Social.fonasa.sched = TaxKernel.Schedule.flat (5 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uy_impo_ley18083_art87_20261127.txt (sha256 dd2e8f052af3dcdf, offset 387), in force: Ley 18.083 art. 87 (IMPO, current text, fetched 27.11.2026; copied by A25 from exchange/law/UY + ARCHIVE_INDEX): employer pension contribution to the BPS 7,5 % on all remuneration subject to social security contributions: "Aporte patronal jubilatorio -Tasa genérica-. Fíjase en el 7,5% (siete y medio por ciento)". Reviewed. -/
theorem anchor_UyGlobal_Social_jub_a25 : UyGlobal.Social.jub.sched = TaxKernel.Schedule.flat (75 * 10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uy_impo_ley19690_20261127.txt (sha256 53899a036437ccfc, offset 5199), in force: Ley 19.690 art. 10 (IMPO, fetched 27.11.2026; copied by A25 from exchange/law/UY + ARCHIVE_INDEX): special social security contribution of 0,025 % of the items subject to contributions (Ley 16.713 art. 153), Fondo de Garantía de Créditos Laborales (wage 1 000 000 -> 250): "especial de seguridad social de 0,025% de las partidas que constituyan materia gravada a que refiere el artículo 153 de la Ley N° 16.713, de 3 de setiembre de 1995, a fin de financiar las prestaciones previstas en la presente ley con cargo al Fondo de Garant". Reviewed. -/
theorem anchor_UyGlobal_Social_fgclAmount_a25 : UyGlobal.Social.fgclAmount 1000000 = 1000000 * 25 / 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_valores_hist_id12_tope_c.html (sha256 de0e2caf51c7a0b1, offset 3025), in force: BPS Valores históricos, Tope de aportación jubilatoria (Ley 16.713 arts. 7 C and 181), held bps_valores_hist_id12_tope_c.html: $ 288.836 from February 2026, $ 272.564 from February 2025 (applies January 2026). Conditions: monthly cap on employee pension base: modelled; January/February split: modelled.: "<td align="left">Febrero/2026</td><td class="celda-numero">$ 288.836,00</td></tr><tr><td align="left">Febrero/2025</td><td class="celda-numero">$ 272.564,00</td>". Reviewed. -/
-- provenance: statute (BPS tope 'Febrero/2026 $ 288.836,00')
theorem anchor_UyTax26_montepioMonthlyCap_o6 : UyTax26.montepioMonthlyCap = 288836 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dgi_bpc.html (sha256 823da4b416877417, offset 29626), in force: DGI table of BPC values: Decreto 11/026 of 20.1.2026, BPC $ 6.864 from 1.1.2026.: "Decreto Nº 11/026 de 20.01.026&nbsp;</td><td data-title="Monto ($)">6.864</td><td data-title="Vigencia">01.01.026". Reviewed. -/
-- provenance: statute (Decreto 11/026: BPC '6.864' from '01.01.026')
theorem anchor_UyTax26_bpc_o6 : UyTax26.bpc = 6864 := by decide
