import CoGlobal.Corporate
import CoGlobal.F1Gifts18
import CoGlobal.SharedWiring
import CoGlobal.Y2026.Consumption
import CoGlobal.Y2026.Pit.Params
import CoGlobal.Y2026.Property
import CoGlobal.Y2026.Social

/-!
# CoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: Resolución DIAN 000238 de 2025, art. 1 (sustituye el art. 1.2.1 de la Res. 000227 de 2025; ET art. 868), UVT for 2026: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoTax26_uvtFor_2026 : CoTax26.uvtFor 2026 = 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley_0100_1993.txt (sha256 3079684774f5c5f1, offset 25562), in force: Ley 100 de 1993 art. 18 (as modified by Ley 797 de 2003), SUIN / Secretaría del Senado compiled text: IBC at most 25 SMMLV; SMMLV 2026 not anchored here (decree not saved): "El límite de la base de cotización será de veinticinco (25) salarios mínimos legales mensuales vigentes para trabajadores del sector público y privado". Reviewed. -/
theorem anchor_CoGlobal_Y2026_Social_ibc26 : CoGlobal.Y2026.Social.ibc26 (12 * 100000000) = 25 * CoGlobal.Y2026.Social.smmlv26 ∧ CoGlobal.Y2026.Social.ibc26 12 = CoGlobal.Y2026.Social.smmlv26 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et/estatuto_tributario_pr012.txt (sha256 b95a68c93741b644, offset 31336), in force: ET art. 296-3 (Ley 2277 de 2022 art. 38) table and parágrafo (1,5 % band for 2023-2026), compiled ET; UVT 2026 52 374 (DIAN Res. 000238 de 2025, law/dian_res_0238_2025.txt): "ARTÍCULO 296-3 TARIFA. <Artículo adicionado por el artículo 38 de la Ley 2277 de 2022. El nuevo texto es el siguiente:> El impuesto al patrimonio se determinará de acuerdo con la siguiente tabla: Rangos UVT Tarifa marginal Impuesto Desde Hasta >0 72.000 0,0% 0 > 72.000 122.000 0,5% (Base Gravable en UVT menos 72.000 UVT) x 0,5% > 122.000 239.000 1,0% (Base Gravable en UVT menos 122.000 UVT) x 1,0%". Reviewed. -/
theorem anchor_CoGlobal_Y2026_Property_wtScale : CoGlobal.Y2026.Property.wtScale = TaxKernel.Schedule.ofList [(0, 0), (72000 * 52374, 50), (122000 * 52374, 100), (239000 * 52374, 150)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et/estatuto_tributario_pr012.txt (sha256 b95a68c93741b644, offset 22892), in force: ET art. 295-3 (Ley 2277 de 2022): first 12 000 UVT of the home excluded; UVT 2026 52 374 (DIAN Res. 000238 de 2025): "primeras doce mil (12.000) UVT del valor patrimonial de su casa o apartamento de habitación". Reviewed. -/
theorem anchor_CoGlobal_Y2026_Property_wt : CoGlobal.Y2026.Property.wt.homeExempt = 12000 * 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0003_2026_20261211.txt (sha256 c52387a925b93e99, offset 9846), in force: DIAN Resolución 000003 de 2026 art. 1 num. 1 (normograma.dian.gov.co, from 1.2.2026): gasolina corriente $801,27 per gallon (centavos x 10^9 / US gallon in the model): "1. El Impuesto Nacional a la Gasolina Corriente se liquidará a razón de $801,27 por galón, el de Gasolina Extra a razón de $1.520,78 por galón y el Impuesto Nacional al ACPM se liquidará a razón de $766,93 por galón.". Reviewed. -/
theorem anchor_CoGlobal_Y2026_Consumption_gas26 : CoGlobal.Y2026.Consumption.gas26.perUnitNum = 80127 * 1000000000 ∧ CoGlobal.Y2026.Consumption.gas26.perUnitDen = 100 * 3785411784 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0003_2026_20261211.txt (sha256 c52387a925b93e99, offset 9846), in force: DIAN Resolución 000003 de 2026 art. 1 num. 1: ACPM $766,93 per gallon from 1.2.2026: "1. El Impuesto Nacional a la Gasolina Corriente se liquidará a razón de $801,27 por galón, el de Gasolina Extra a razón de $1.520,78 por galón y el Impuesto Nacional al ACPM se liquidará a razón de $766,93 por galón.". Reviewed. -/
theorem anchor_CoGlobal_Y2026_Consumption_acpm26 : CoGlobal.Y2026.Consumption.acpm26.perUnitNum = 76693 * 1000000000 ∧ CoGlobal.Y2026.Consumption.acpm26.perUnitDen = 100 * 3785411784 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et/estatuto_tributario_pr010.txt (sha256 a4023889a8739052, offset 9238), in force: Estatuto Tributario art. 240 (Ley 2277 de 2022 art. 10), compiled ET: 35 %: "ARTÍCULO 240. TARIFA GENERAL PARA PERSONAS JURÍDICAS. <Artículo modificado por el artículo 10 de la Ley 2277 de 2022. El nuevo texto es el siguiente:> La tarifa general del impuesto sobre la renta aplicable a las sociedades nacionales y sus asimiladas, los establecimientos permanentes de entidades del exterior y las personas jurídicas extranjeras con o sin residencia en el pais, obligadas a presen". Reviewed. -/
theorem anchor_CoGlobal_Corporate_regime : CoGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat 3500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: DIAN Resolución 000238 de 2025 art. 1: UVT 2026 = $52.374: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoGlobal_SharedWiring_uvtOf : CoGlobal.SharedWiring.uvtOf 2026 = 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: DIAN Resolución 000238 de 2025 art. 1: UVT 2026 = $52.374: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoGlobal_F1Gifts18_uvtOf : CoGlobal.F1Gifts18.uvtOf 2026 = 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: DIAN Resolución 000238 de 2025 art. 1: UVT 2026 = $52.374: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoGlobal_Corporate_simpleUvt : CoGlobal.Corporate.simpleUvt 2026 = 52374 := by decide
