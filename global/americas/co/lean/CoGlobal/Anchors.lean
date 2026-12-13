import CoGlobal.Consumption
import CoGlobal.Corporate
import CoGlobal.CxeConcepts
import CoGlobal.EmployeeContributions
import CoGlobal.F1Gifts18
import CoGlobal.Flows
import CoGlobal.PaidPensionHealth
import CoGlobal.ResidentWealth
import CoGlobal.SharedWiring
import CoGlobal.SpousalCashInheritance
import CoGlobal.Y2026.Capital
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: Res. DIAN 000238 de 2025 art. 1 (law/dian_res_0238_2025.txt, the text A1 accepted for CoTax26.uvtFor): UVT 2026 $52.374: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoGlobal_Flows_uvt26_a22 : CoGlobal.Flows.uvt26 = 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0193_2024.txt (sha256 199f303bef20c270, offset 3514), in force: Res. DIAN 000193 de 2024 art. 1 (law/dian_res_0193_2024.txt): UVT 2025 $49.799: "Fijar en cuarenta y nueve mil setecientos noventa y nueve pesos ($49.799) el valor de la Unidad de Valor Tributario (UVT) que regirá durante el año 2025.". Reviewed. -/
theorem anchor_CoGlobal_Flows_uvt25_a22 : CoGlobal.Flows.uvt25 = 49799 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: Res. DIAN 000238 de 2025 art. 1 (law/dian_res_0238_2025.txt, the text A1 accepted for CoTax26.uvtFor): UVT 2026 $52.374: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoGlobal_Y2026_Capital_uvt26_a22 : CoGlobal.Y2026.Capital.uvt26 = 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: Res. DIAN 000238 de 2025 art. 1 (law/dian_res_0238_2025.txt, the text A1 accepted for CoTax26.uvtFor): UVT 2026 $52.374: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoGlobal_Y2026_Property_uvt_a22 : CoGlobal.Y2026.Property.uvt = 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: Res. DIAN 000238 de 2025 art. 1 (law/dian_res_0238_2025.txt, the text A1 accepted for CoTax26.uvtFor): UVT 2026 $52.374: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoGlobal_PaidPensionHealth_uvt_2026_a22 : CoGlobal.PaidPensionHealth.uvt 2026 = 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0193_2024.txt (sha256 199f303bef20c270, offset 3514), in force: Res. DIAN 000193 de 2024 art. 1 (law/dian_res_0193_2024.txt): UVT 2025 $49.799 (the model's value for years other than 2026, i.e. 2025): "Fijar en cuarenta y nueve mil setecientos noventa y nueve pesos ($49.799) el valor de la Unidad de Valor Tributario (UVT) que regirá durante el año 2025.". Reviewed. -/
theorem anchor_CoGlobal_PaidPensionHealth_uvt_2025_a22 : CoGlobal.PaidPensionHealth.uvt 2025 = 49799 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: Res. DIAN 000238 de 2025 art. 1 (law/dian_res_0238_2025.txt, the text A1 accepted for CoTax26.uvtFor): UVT 2026 $52.374: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoGlobal_ResidentWealth_uvt_2026_a22 : CoGlobal.ResidentWealth.uvt 2026 = 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0193_2024.txt (sha256 199f303bef20c270, offset 3514), in force: Res. DIAN 000193 de 2024 art. 1 (law/dian_res_0193_2024.txt): UVT 2025 $49.799 (the model's value for years other than 2026, i.e. 2025): "Fijar en cuarenta y nueve mil setecientos noventa y nueve pesos ($49.799) el valor de la Unidad de Valor Tributario (UVT) que regirá durante el año 2025.". Reviewed. -/
theorem anchor_CoGlobal_ResidentWealth_uvt_2025_a22 : CoGlobal.ResidentWealth.uvt 2025 = 49799 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0238_2025.txt (sha256 cc5411790fbdeca6, offset 5012), in force: Res. DIAN 000238 de 2025 art. 1 (law/dian_res_0238_2025.txt, the text A1 accepted for CoTax26.uvtFor): UVT 2026 $52.374: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026". Reviewed. -/
theorem anchor_CoGlobal_SpousalCashInheritance_uvt_2026_a22 : CoGlobal.SpousalCashInheritance.uvt 2026 = 52374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0193_2024.txt (sha256 199f303bef20c270, offset 3514), in force: Res. DIAN 000193 de 2024 art. 1 (law/dian_res_0193_2024.txt): UVT 2025 $49.799 (the model's value for years other than 2026, i.e. 2025): "Fijar en cuarenta y nueve mil setecientos noventa y nueve pesos ($49.799) el valor de la Unidad de Valor Tributario (UVT) que regirá durante el año 2025.". Reviewed. -/
theorem anchor_CoGlobal_SpousalCashInheritance_uvt_2025_a22 : CoGlobal.SpousalCashInheritance.uvt 2025 = 49799 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/co_decreto_1469_2025.txt (sha256 f2a3bb04a6a8a19c, offset 37516), in force: Decreto 1469 de 2025 art. 1 (D.O. 53.350), rige 1.1.2026; Decreto 0159 de 2026 (transitory) keeps the same amount; in force 2026: "Fijar a partir del primero (1o) de enero de 2026 como Salario Mínimo Legal Mensual, la suma de UN MILLÓN SETECIENTOS CINCUENTA MIL NOVECIENTOS CINCO PESOS ($1.750.905)". Reviewed. -/
theorem anchor_O2_CoGlobal_Y2026_Social_smmlv26 : CoGlobal.Y2026.Social.smmlv26 = 1750905 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/co_decreto_1469_2025.txt (sha256 f2a3bb04a6a8a19c, offset 37516), in force: Decreto 1469 de 2025 art. 1, rige 1.1.2026 (2026 key only; 2025 value 1 423 500 not re-read here): "Fijar a partir del primero (1o) de enero de 2026 como Salario Mínimo Legal Mensual, la suma de UN MILLÓN SETECIENTOS CINCUENTA MIL NOVECIENTOS CINCO PESOS ($1.750.905)". Reviewed. -/
theorem anchor_O2_CoGlobal_EmployeeContributions_minimumWage : CoGlobal.EmployeeContributions.minimumWage 2026 = 1750905 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dian_res_0247_2025_20261212.txt (sha256 fe7caa70c95ee4a8, offset 4624), in force: Res. DIAN 000247 de 2025 art. 1 (Res. 227/2025 art. 1.2.1.1.3, D.O. 53.354 of 31.12.2025, rige from publication) under ET art. 513-4 par.: 2026 tariff per 100 ml $0 under 5 g, $40 5-9 g, $68 9 g+; model money per litre x10 => 400, 680; in force 2026: "Mayor o igual a cinco gramos (5 gr) y menor a nueve gramos (9 gr) de azúcares añadidos $40 Mayor o igual a nueve gramos (9 gr) de azúcares añadidos $68". Reviewed. -/
theorem anchor_O2_CoGlobal_Y2026_Consumption_bebidas26 : CoGlobal.Y2026.Consumption.bebidas26.sugarBands = [(0, 0, 1), (5000, 400, 1), (9000, 680, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et/estatuto_tributario_pr021.txt (sha256 fce48fc4fcf1c3bd, offset 34017), in force: ET art. 513-4 (Ley 2277 de 2022 art. 54), Secretaría del Senado consolidation updated 15.11.2026: 2025 tariff $0 / $38 / $65 per 100 ml (x10 per litre => 380, 650); this is the 2025 rule; 2026 uses bebidas26 (Res. 247/2025): "Para el año 2025: Contenido en 100 ml Tarifa (porcada 100 ml) 2025 Menor a cinco gramos (5 gr) de azúcares añadidos $0 Mayor o igual a cinco gramos (5 gr) y menor a nueve gramos (9 gr) de azúcares añadidos $38 Mayor o igual a nueve gramos (9 gr) de azúcares añadidos $65". Reviewed. -/
theorem anchor_O2_CoGlobal_Consumption_bebidas : CoGlobal.Consumption.bebidas.sugarBands = [(0, 0, 1), (5000, 380, 1), (9000, 650, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et/estatuto_tributario_pr035.txt (sha256 52110166ffeeafe3, offset 64354), in force: ET art. 872 «La tarifa del gravamen a los movimientos financieros será del cuatro por mil (4 x 1.000)» (Ley 1819 art. 214) and art. 879 num. 1 (Ley 1739 art. 47) 350 UVT a month, same file; UVT 2025 49 799 / 2026 52 374 already anchored (Res. 193/2024, 238/2025); in force 2026. Expected caps 12*350*49799=209155800, 12*350*52374=219970800. Single-account designation condition: not modelled (input: savingsDebits flow): "que no excedan mensualmente de trescientos cincuenta (350) UVT". Reviewed. -/
theorem anchor_O2_CoGlobal_Flows_levies : CoGlobal.Flows.levies.map (fun l => (l.rateNum, l.rateDen, l.exemptCap)) = [(4, 1000, some 209155800), (4, 1000, some 219970800)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et/estatuto_tributario_pr010.txt (sha256 a4023889a8739052, offset 72259), in force: ET art. 257 (Ley 1819 art. 105) 25 % discount, not deductible; art. 258 (Ley 1819 art. 106) «tomados en su conjunto no podrán exceder del 25% del impuesto sobre la renta a cargo» (same file); in force 2026. Donee qualification (régimen especial) not modelled; carry-forward of excess not modelled: "no serán deducibles del impuesto sobre la renta y complementarios, pero darán lugar a un descuento del impuesto sobre la renta y complementarios, equivalente al 25%". Reviewed. -/
theorem anchor_O2_CoGlobal_CxeConcepts_params26 : CoGlobal.CxeConcepts.params26.don.map (fun d => (d.deductible, d.creditBp, d.creditCapTaxBp)) = some (false, 2500, 2500) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et/estatuto_tributario_pr013.txt (sha256 31498ce3f6a0d7e7, offset 13264), in force: ET art. 314 (Ley 2277 de 2022 art. 33): ganancia ocasional rate 15 % (model 3/20); in force 2026. Art. 307 exempt amounts not modelled (stated in the model statute string): "en virtud de donaciones o asignaciones modales, es quince por ciento (15%)". Reviewed. -/
theorem anchor_O2_CoGlobal_F1Gifts18_classes26 : (CoGlobal.F1Gifts18.classes26.head?.bind (·.rate)).map (fun r => (r.bands.map (·.rateNum), r.rateDen)) = some ([3], 20) := by decide
