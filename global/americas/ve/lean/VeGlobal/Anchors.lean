import VeGlobal.Consumption
import VeGlobal.Pit
import VeGlobal.Property
import VeGlobal.Social

/-!
# VeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go6507ext_ley_iva_reprint.txt (sha256 fa955f206289d5a7, offset 89421), in force: Ley que establece el IVA, reprint G.O. 6.507 Ext. of 29.1.2020, art. 63 (general rate until the Executive sets another under art. 27; no other rate saved): "Artículo 63. Sin perjuicio de lo dispuesto en el artículo siguiente, la alícuota impositiva general aplicable a las operaciones gravadas, desde la entrada en vigencia de esta Ley, será del dieciséis por ciento (16%)". Reviewed. -/
theorem anchor_VeGlobal_Consumption_vat : VeGlobal.Consumption.vat.standard = 16 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go43140_ut_2025.txt (sha256 a50ef4b8e1872c98, offset 748), in force: SENIAT providencia, G.O. 43.140 (2025): Unidad Tributaria Bs. 43,00 (no later reajuste saved): "SENIAT Providencia mediante la cual se reajusta el valor de la Unidad Tributaria de nueve bolívares (Bs. 9,00) a cuarenta y tres bolívares (Bs. 43,00).". Reviewed. -/
theorem anchor_VeGlobal_Property_ut : VeGlobal.Property.ut = 43 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go41667_ley_igp_2019.txt (sha256 fef7a5f4b2b3f71b, offset 5860), in force: Ley Constitucional del Impuesto a los Grandes Patrimonios (G.O. 41.667, 2019) art. 1 (36 000 000 U.T. for natural persons; the saved text interleaves two columns), times the UT of Bs. 43 (G.O. 43.140): "cuyo patrimonio sea igual o superior a treinta y seis millones servicio del Estado, aun cuando el núcleo principal o la base de sus actividades o de unidades tributarias (36.000.000 U.T.) para las personas naturales". Reviewed. -/
theorem anchor_VeGlobal_Property_threshold : VeGlobal.Property.threshold = 36000000 * 43 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go41667_ley_igp_2019.txt (sha256 fef7a5f4b2b3f71b, offset 15229), in force: Ley Constitucional del Impuesto a los Grandes Patrimonios (G.O. 41.667, 2019): principal home exempt up to 64 000 000 U.T. (two-column text interleaved), times the UT of Bs. 43: "4. La vivienda registrada como principal ante la Administración Tributaria, hasta Artículo 17. Para determinar el valor atribuible a los bienes inmuebles situados por un valor de sesenta y cuatro millones de Unidades Tributarias (64.000.000". Reviewed. -/
theorem anchor_VeGlobal_Property_homeCap : VeGlobal.Property.homeCap = 64000000 * 43 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go42880_decreto_4952.txt (sha256 235ebdd034210bc6, offset 743), in force: Decreto 4.952 (G.O. 42.880, 2024) under the Ley de Protección de las Pensiones de Seguridad Social art. 7 (up to 15 %): rate 9 %: "el nueve por ciento (9%) del total de los pagos realizados por el contribuyente a las trabajadoras y trabajadores". Reviewed. -/
theorem anchor_VeGlobal_Social_lpp : VeGlobal.Social.lpp.sched = TaxKernel.Schedule.flat (9 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go43140_ut_2025.txt (sha256 a50ef4b8e1872c98, offset 787), in force: SENIAT providencia, G.O. 43.140 of 2 June 2025 (U.T. Bs 43,00); no later reajuste found in held texts; Y2026 key uses the same U.T.: "reajusta el valor de la Unidad Tributaria de nueve bolívares (Bs. 9,00) a cuarenta y tres bolívares (Bs. 43,00)". Reviewed.B; lean statement A29. -/
theorem anchor_VeGlobal_withUT_veUT : (VeGlobal.withUT { id := "a29" }).int? "veUT" = some 43 := by decide
