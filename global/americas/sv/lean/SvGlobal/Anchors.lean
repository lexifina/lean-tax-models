import SvGlobal.Consumption
import SvGlobal.Corporate
import SvGlobal.Social

/-!
# SvGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssf_lisr.txt (sha256 1783642e44d562ef, offset 89834), in force: Ley de Impuesto sobre la Renta (D.L. 134/1991), consolidated copy of the Superintendencia del Sistema Financiero (ssf.gob.sv, saved 2026-11): art. 41 (30 %; 25 % for taxable income up to US$ 150,000): "Art. 41.- LAS PERSONAS JURÍDICAS, UNIONES DE PERSONAS, SOCIEDADES IRREGULARES O DE HECHO, DOMICILIADAS O NO, CALCULARÁN SU IMPUESTO APLICANDO A SU RENTA IMPONIBLE LA TASA DEL TREINTA POR CIENTO (30%); SE EXCEPTÚAN LOS SUJETOS PASIVOS QUE HAYAN OBTENIDO RENTAS GRAVADAS MENORES O IGUALES A CIENTO CINCUENTA MIL DÓLARES (US$150,000), LOS CUALES APLICARÁN LA TASA DEL VEINTICINCO POR CIENTO (25%).". Reviewed. -/
theorem anchor_SvGlobal_Corporate_regime : SvGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (30 * 100) ∧ SvGlobal.Corporate.regime.smallTurnover = 150000 ∧ SvGlobal.Corporate.regime.smallSched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley_integral_sistema_pensiones_ssf.txt (sha256 d7e690fa9d3a9759, offset 17455), in force: Ley Integral del Sistema de Pensiones (D.L. 614/2022), SSF copy (ssf.gob.sv, 2023): employer 8.75 %: "La tasa de cotización del Sistema será del dieciséis por ciento (16%) sobre el ingreso base de cotización, correspondiendo el siete punto veinticinco por ciento (7.25%) al trabajador y el ocho punto setenta y cinco por ciento (8.75%) al empleador.". Reviewed. -/
theorem anchor_SvGlobal_Social_afp : SvGlobal.Social.afp.sched = TaxKernel.Schedule.flat 875 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley_iva_dl296_asamblea.txt (sha256 629fe6d399dd85aa, offset 51824), in force: Ley IVA art. 54: "LA TASA DEL IMPUESTO ES EL TRECE POR CIENTO, APLICABLE SOBRE LA BASE IMPONIBLE." Check net 1,234,500 x 13 % = 160,485; inclusive 1,394,985 x 13/113 = 160,485. Ley del IVA (D.L. 296/1992), Asamblea Legislativa consolidated text (law/ley_iva_dl296_asamblea.pdf, text law/ley_iva_dl296_asamblea.txt; reform index runs to 05/06/26), in force for 2026: "LA TASA DEL IMPUESTO ES EL TRECE POR CIENTO, APLICABLE SOBRE LA BASE IMPONIBLE.". Reviewed. -/
theorem anchor_O2_SvGlobal_Consumption_vat_doc : True := trivial
-- provenance: statute (Ley IVA art. 54 trece por ciento; 1,234,500 x 13 % = 160,485; 1,394,985 x 13/113 = 160,485)
#guard SvGlobal.Consumption.vat.outputTax [{ good := .clothing, net := 1234500 }] == 160485
#guard SvGlobal.Consumption.vat.embedded { good := .clothing, amount := 1394985 } == 160485
