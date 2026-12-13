import LcGlobal.Consumption
import LcGlobal.Corporate

/-!
# LcGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_s10.txt (sha256 05ca5fba7ccaafed, offset 694), in force: Value Added Tax Act, Revised Laws of Saint Lucia (2023) s. 10 (1) as amended by S.I. 101/2016 (attorneygeneralchambers.com): "10. Rate of tax (1) The amount of tax shall be calculated in accordance with this Act at the rate of 12.5% of the value of taxable goods or services imported into Saint Lucia or of the value of taxable supplies of goods or services except in the case of a supply that is zero rated.". Reviewed. -/
theorem anchor_LcGlobal_Consumption_vat : LcGlobal.Consumption.vat.standard = 125 * 100 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lc_ita_schedule5_agc.html (sha256 e2a6b29d4709c4ed, offset 23428), in force: ITA Cap. 15.02 Schedule 5, Attorney General's Chambers revised laws page (copy of exchange/law/LC, ARCHIVE_INDEX line), amended by Act 21 of 2022, rows for 2023 onward; no later amendment of Schedule 5 in the mirror (Acts 2 and 10 of 2026 do not touch it) -> in force 2026. Para 2(a)(vi): companies 30 %. Conditions: resident company general rate: modelled; other para 2 classes (insurance, (aa)): not modelled.: "for income year 2005 and subsequent income years-30%". Reviewed. -/
-- provenance: statute (ITA Sched. 5 para 2(a)(vi) 'for income year 2005 and subsequent income years-30%')
theorem anchor_LcGlobal_Corporate_regime_o6 : LcGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat 3000 := by decide
